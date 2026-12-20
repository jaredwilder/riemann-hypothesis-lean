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
namespace RB2_H_c14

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

theorem pt0 : ((-4997323129/5000000000) ≤ Real.cos (6501/2048) ∧ Real.cos (6501/2048) ≤ (-9994646257/10000000000)) ∧ ((-327179127/10000000000) ≤ Real.sin (6501/2048) ∧ Real.sin (6501/2048) ≤ (-163589563/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 19 32 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 18 32 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1505913303/2000000000) ≤ Real.cos (4963/2048) ∧ Real.cos (4963/2048) ≤ (-3764783257/5000000000)) ∧ ((3290350593/5000000000) ≤ Real.sin (4963/2048) ∧ Real.sin (4963/2048) ≤ (6580701187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 19 32 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 18 32 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((4989460239/5000000000) ≤ Real.cos (133/2048) ∧ Real.cos (133/2048) ≤ (9978920479/10000000000)) ∧ ((648957687/10000000000) ≤ Real.sin (133/2048) ∧ Real.sin (133/2048) ≤ (81119711/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 19 32 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 18 32 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9994966657/10000000000) ≤ Real.cos (6369/2048) ∧ Real.cos (6369/2048) ≤ (-78085677/78125000)) ∧ ((158620243/5000000000) ≤ Real.sin (6369/2048) ∧ Real.sin (6369/2048) ≤ (317240487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 19 32 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 18 32 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((3868875019/5000000000) ≤ Real.cos (11463/2048) ∧ Real.cos (11463/2048) ≤ (7737750039/10000000000)) ∧ ((-6334605303/10000000000) ≤ Real.sin (11463/2048) ∧ Real.sin (11463/2048) ≤ (-3167302651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 19 32 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 18 32 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((763579647/5000000000) ≤ Real.cos (2903/2048) ∧ Real.cos (2903/2048) ≤ (305431859/2000000000)) ∧ ((4941350637/5000000000) ≤ Real.sin (2903/2048) ∧ Real.sin (2903/2048) ≤ (395308051/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 19 32 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 18 32 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4976172741/5000000000) ≤ Real.cos (3317/1024) ∧ Real.cos (3317/1024) ≤ (-9952345481/10000000000)) ∧ ((-975099701/10000000000) ≤ Real.sin (3317/1024) ∧ Real.sin (3317/1024) ≤ (-9750997/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 19 32 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 18 32 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1334035369/10000000000) ≤ Real.cos (9925/2048) ∧ Real.cos (9925/2048) ≤ (133403537/1000000000)) ∧ ((-396424721/400000000) ≤ Real.sin (9925/2048) ∧ Real.sin (9925/2048) ≤ (-1238827253/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 19 32 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 18 32 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9999998719/10000000000) ≤ Real.cos (12869/2048) ∧ Real.cos (12869/2048) ≤ (7812499/7812500)) ∧ ((506099/1000000000) ≤ Real.sin (12869/2048) ∧ Real.sin (12869/2048) ≤ (5060991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 19 32 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 18 32 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((2662753461/10000000000) ≤ Real.cos (2665/2048) ∧ Real.cos (2665/2048) ≤ (1331376731/5000000000)) ∧ ((9638970069/10000000000) ≤ Real.sin (2665/2048) ∧ Real.sin (2665/2048) ≤ (963897007/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 19 32 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 18 32 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-7940754211/10000000000) ≤ Real.cos (637/256) ∧ Real.cos (637/256) ≤ (-794075421/1000000000)) ∧ ((759774047/1250000000) ≤ Real.sin (637/256) ∧ Real.sin (637/256) ≤ (6078192377/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 19 32 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 18 32 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-452594153/500000000) ≤ Real.cos (7333/2048) ∧ Real.cos (7333/2048) ≤ (-9051883059/10000000000)) ∧ ((-212505371/500000000) ≤ Real.sin (7333/2048) ∧ Real.sin (7333/2048) ≤ (-4250107419/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 19 32 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 18 32 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((-150980943/1250000000) ≤ Real.cos (9403/2048) ∧ Real.cos (9403/2048) ≤ (-1207847543/10000000000)) ∧ ((-992678721/1000000000) ≤ Real.sin (9403/2048) ∧ Real.sin (9403/2048) ≤ (-9926787209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 19 32 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 18 32 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-2496776143/2500000000) ≤ Real.cos (3269/1024) ∧ Real.cos (3269/1024) ≤ (-9987104571/10000000000)) ∧ ((-507683251/10000000000) ≤ Real.sin (3269/1024) ∧ Real.sin (3269/1024) ≤ (-2030733/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 37 64 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 36 64 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-771599673/1000000000) ≤ Real.cos (2511/1024) ∧ Real.cos (2511/1024) ≤ (-7715996729/10000000000)) ∧ ((3180542189/5000000000) ≤ Real.sin (2511/1024) ∧ Real.sin (2511/1024) ≤ (6361084379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 37 64 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 36 64 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((994846961/1000000000) ≤ Real.cos (13/128) ∧ Real.cos (13/128) ≤ (9948469611/10000000000)) ∧ ((1013879881/10000000000) ≤ Real.sin (13/128) ∧ Real.sin (13/128) ≤ (506939941/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 37 64 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 36 64 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-2499855519/2500000000) ≤ Real.cos (807/256) ∧ Real.cos (807/256) ≤ (-399976883/400000000)) ∧ ((-107508893/10000000000) ≤ Real.sin (807/256) ∧ Real.sin (807/256) ≤ (-26877223/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 37 64 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 36 64 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((401449411/500000000) ≤ Real.cos (1445/256) ∧ Real.cos (1445/256) ≤ (8028988221/10000000000)) ∧ ((-2980576629/5000000000) ≤ Real.sin (1445/256) ∧ Real.sin (1445/256) ≤ (-5961153257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 37 64 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 36 64 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((509346549/5000000000) ≤ Real.cos (47/32) ∧ Real.cos (47/32) ≤ (1018693099/10000000000)) ∧ ((9947977903/10000000000) ≤ Real.sin (47/32) ∧ Real.sin (47/32) ≤ (621748619/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 37 64 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 36 64 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-9884167649/10000000000) ≤ Real.cos (3373/1024) ∧ Real.cos (3373/1024) ≤ (-308880239/312500000)) ∧ ((-1517639579/10000000000) ≤ Real.sin (3373/1024) ∧ Real.sin (3373/1024) ≤ (-758819789/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 37 64 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 36 64 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((1907321107/10000000000) ≤ Real.cos (2511/512) ∧ Real.cos (2511/512) ≤ (476830277/2500000000)) ∧ ((-2454105313/2500000000) ≤ Real.sin (2511/512) ∧ Real.sin (2511/512) ≤ (-9816421251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 37 64 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 36 64 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((4990540151/5000000000) ≤ Real.cos (63/1024) ∧ Real.cos (63/1024) ≤ (9981080303/10000000000)) ∧ ((153711581/2500000000) ≤ Real.sin (63/1024) ∧ Real.sin (63/1024) ≤ (24593853/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 37 64 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 36 64 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((2050732177/10000000000) ≤ Real.cos (1397/1024) ∧ Real.cos (1397/1024) ≤ (1025366089/5000000000)) ∧ ((9787466349/10000000000) ≤ Real.sin (1397/1024) ∧ Real.sin (1397/1024) ≤ (195749327/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 37 64 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 36 64 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-4160586723/5000000000) ≤ Real.cos (2615/1024) ∧ Real.cos (2615/1024) ≤ (-1664234689/2000000000)) ∧ ((5545996077/10000000000) ≤ Real.sin (2615/1024) ∧ Real.sin (2615/1024) ≤ (2772998039/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 37 64 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 36 64 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 38 64 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 37 64 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 38 64 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 37 64 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 38 64 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 37 64 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 38 64 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 37 64 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 38 64 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 37 64 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 38 64 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 37 64 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 38 64 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 37 64 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 38 64 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 37 64 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 38 64 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 37 64 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 38 64 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 37 64 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 20 32 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 19 32 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 20 32 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 19 32 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 20 32 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 19 32 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 20 32 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 19 32 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 20 32 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 19 32 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 20 32 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 19 32 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 20 32 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 19 32 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 20 32 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 19 32 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 20 32 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 19 32 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 20 32 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 19 32 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 20 32 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 19 32 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((-8745173531/10000000000) ≤ Real.cos (7471/2048) ∧ Real.cos (7471/2048) ≤ (-874517353/1000000000)) ∧ ((-242497113/500000000) ≤ Real.sin (7471/2048) ∧ Real.sin (7471/2048) ≤ (-4849942259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 20 32 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 19 32 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((-128084319/2500000000) ≤ Real.cos (4773/1024) ∧ Real.cos (4773/1024) ≤ (-20493491/400000000)) ∧ ((-4993433451/5000000000) ≤ Real.sin (4773/1024) ∧ Real.sin (4773/1024) ≤ (-9986866901/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 20 32 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 19 32 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-399169217/400000000) ≤ Real.cos (3283/1024) ∧ Real.cos (3283/1024) ≤ (-1247403803/1250000000)) ∧ ((-128834799/2000000000) ≤ Real.sin (3283/1024) ∧ Real.sin (3283/1024) ≤ (-322086997/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-7850869439/10000000000) ≤ Real.cos (2533/1024) ∧ Real.cos (2533/1024) ≤ (-3925434719/5000000000)) ∧ ((24775423/40000000) ≤ Real.sin (2533/1024) ∧ Real.sin (2533/1024) ≤ (6193855751/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((9917030879/10000000000) ≤ Real.cos (33/256) ∧ Real.cos (33/256) ≤ (61981443/62500000)) ∧ ((321373861/2500000000) ≤ Real.sin (33/256) ∧ Real.sin (33/256) ≤ (257099089/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-4995487311/5000000000) ≤ Real.cos (6521/2048) ∧ Real.cos (6521/2048) ≤ (-9990974621/10000000000)) ∧ ((-212382971/5000000000) ≤ Real.sin (6521/2048) ∧ Real.sin (6521/2048) ≤ (-424765941/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((1029540717/1250000000) ≤ Real.cos (11633/2048) ∧ Real.cos (11633/2048) ≤ (8236325737/10000000000)) ∧ ((-708904727/1250000000) ≤ Real.sin (11633/2048) ∧ Real.sin (11633/2048) ≤ (-1134247563/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((634294981/10000000000) ≤ Real.cos (3087/2048) ∧ Real.cos (3087/2048) ≤ (317147491/5000000000)) ∧ ((9979863219/10000000000) ≤ Real.sin (3087/2048) ∧ Real.sin (3087/2048) ≤ (498993161/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-4906812677/5000000000) ≤ Real.cos (3415/1024) ∧ Real.cos (3415/1024) ≤ (-9813625353/10000000000)) ∧ ((-384330973/2000000000) ≤ Real.sin (3415/1024) ∧ Real.sin (3415/1024) ≤ (-120103429/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 33 64 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 32 64 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((72874333/312500000) ≤ Real.cos (10133/2048) ∧ Real.cos (10133/2048) ≤ (2331978657/10000000000)) ∧ ((-4862146531/5000000000) ≤ Real.sin (10133/2048) ∧ Real.sin (10133/2048) ≤ (-9724293061/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 33 64 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 32 64 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((2485720123/2500000000) ≤ Real.cos (219/2048) ∧ Real.cos (219/2048) ≤ (9942880493/10000000000)) ∧ ((1067299163/10000000000) ≤ Real.sin (219/2048) ∧ Real.sin (219/2048) ≤ (266824791/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 33 64 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 32 64 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((1981299/12500000) ≤ Real.cos (2891/2048) ∧ Real.cos (2891/2048) ≤ (1585039201/10000000000)) ∧ ((9873583479/10000000000) ≤ Real.sin (2891/2048) ∧ Real.sin (2891/2048) ≤ (246839587/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 33 64 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 32 64 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-8584454243/10000000000) ≤ Real.cos (5331/2048) ∧ Real.cos (5331/2048) ≤ (-4292227121/5000000000)) ∧ ((5129049167/10000000000) ≤ Real.sin (5331/2048) ∧ Real.sin (5331/2048) ≤ (320565573/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 33 64 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 32 64 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-8487719917/10000000000) ≤ Real.cos (7575/2048) ∧ Real.cos (7575/2048) ≤ (-2121929979/2500000000)) ∧ ((-660948781/1250000000) ≤ Real.sin (7575/2048) ∧ Real.sin (7575/2048) ≤ (-5287590247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 33 64 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 32 64 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((-4986412419/5000000000) ≤ Real.cos (6585/2048) ∧ Real.cos (6585/2048) ≤ (-9972824837/10000000000)) ∧ ((-11511339/156250000) ≤ Real.sin (6585/2048) ∧ Real.sin (6585/2048) ≤ (-147345139/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((989147323/1000000000) ≤ Real.cos (151/1024) ∧ Real.cos (151/1024) ≤ (9891473231/10000000000)) ∧ ((1469271019/10000000000) ≤ Real.sin (151/1024) ∧ Real.sin (151/1024) ≤ (73463551/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((-9979854743/10000000000) ≤ Real.cos (1641/512) ∧ Real.cos (1641/512) ≤ (-4989927371/5000000000)) ∧ ((-634428347/10000000000) ≤ Real.sin (1641/512) ∧ Real.sin (1641/512) ≤ (-317214173/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((8366971133/10000000000) ≤ Real.cos (11681/2048) ∧ Real.cos (11681/2048) ≤ (4183485567/5000000000)) ∧ ((-5476659023/10000000000) ≤ Real.sin (11681/2048) ∧ Real.sin (11681/2048) ≤ (-2738329511/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((190361397/5000000000) ≤ Real.cos (3139/2048) ∧ Real.cos (3139/2048) ≤ (76144559/2000000000)) ∧ ((9992749879/10000000000) ≤ Real.sin (3139/2048) ∧ Real.sin (3139/2048) ≤ (249818747/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((-9756348021/10000000000) ≤ Real.cos (6887/2048) ∧ Real.cos (6887/2048) ≤ (-487817401/500000000)) ∧ ((-2194008501/10000000000) ≤ Real.sin (6887/2048) ∧ Real.sin (6887/2048) ≤ (-4388017/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((2611115487/10000000000) ≤ Real.cos (637/128) ∧ Real.cos (637/128) ≤ (81597359/312500000)) ∧ ((-4826543171/5000000000) ≤ Real.sin (637/128) ∧ Real.sin (637/128) ≤ (-9653086341/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((990601873/1000000000) ≤ Real.cos (281/2048) ∧ Real.cos (281/2048) ≤ (9906018731/10000000000)) ∧ ((341942329/2500000000) ≤ Real.sin (281/2048) ∧ Real.sin (281/2048) ≤ (1367769317/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((635461493/5000000000) ≤ Real.cos (739/512) ∧ Real.cos (739/512) ≤ (1270922987/10000000000)) ∧ ((198378179/200000000) ≤ Real.sin (739/512) ∧ Real.sin (739/512) ≤ (9918908951/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((-4373813481/5000000000) ≤ Real.cos (2699/1024) ∧ Real.cos (2699/1024) ≤ (-8747626961/10000000000)) ∧ ((2422757857/5000000000) ≤ Real.sin (2699/1024) ∧ Real.sin (2699/1024) ≤ (969103143/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-8304790471/10000000000) ≤ Real.cos (1911/512) ∧ Real.cos (1911/512) ≤ (-830479047/1000000000)) ∧ ((-2785249327/5000000000) ≤ Real.sin (1911/512) ∧ Real.sin (1911/512) ≤ (-5570498653/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((178251693/5000000000) ≤ Real.cos (2431/512) ∧ Real.cos (2431/512) ≤ (356503387/10000000000)) ∧ ((-9993643247/10000000000) ≤ Real.sin (2431/512) ∧ Real.sin (2431/512) ≤ (-4996821623/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp168 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 33 64 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 32 64 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt170 : ((-1995193219/2000000000) ≤ Real.cos (411/128) ∧ Real.cos (411/128) ≤ (-4987983047/5000000000)) ∧ ((-692892833/10000000000) ≤ Real.sin (411/128) ∧ Real.sin (411/128) ≤ (-21652901/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp171 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((-1974005903/2500000000) ≤ Real.cos (5081/2048) ∧ Real.cos (5081/2048) ≤ (-7896023611/10000000000)) ∧ ((6136188647/10000000000) ≤ Real.sin (5081/2048) ∧ Real.sin (5081/2048) ≤ (767023581/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp174 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt176 : ((1980935659/2000000000) ≤ Real.cos (283/2048) ∧ Real.cos (283/2048) ≤ (1238084787/1250000000)) ∧ ((1377442509/10000000000) ≤ Real.sin (283/2048) ∧ Real.sin (283/2048) ≤ (137744251/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp177 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt179 : ((-1997218791/2000000000) ≤ Real.cos (3271/1024) ∧ Real.cos (3271/1024) ≤ (-4993046977/5000000000)) ∧ ((-527188333/10000000000) ≤ Real.sin (3271/1024) ∧ Real.sin (3271/1024) ≤ (-131797083/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp180 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt182 : ((32430541/39062500) ≤ Real.cos (11657/2048) ∧ Real.cos (11657/2048) ≤ (8302218497/10000000000)) ∧ ((-2787165587/5000000000) ≤ Real.sin (11657/2048) ∧ Real.sin (11657/2048) ≤ (-5574331173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp183 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt185 : ((126887447/2500000000) ≤ Real.cos (3113/2048) ∧ Real.cos (3113/2048) ≤ (507549789/10000000000)) ∧ ((4993555677/5000000000) ≤ Real.sin (3113/2048) ∧ Real.sin (3113/2048) ≤ (1997422271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp186 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt188 : ((-4892715741/5000000000) ≤ Real.cos (6859/2048) ∧ Real.cos (6859/2048) ≤ (-9785431481/10000000000)) ∧ ((-2060420037/10000000000) ≤ Real.sin (6859/2048) ∧ Real.sin (6859/2048) ≤ (-515105009/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp189 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt191 : ((98777511/400000000) ≤ Real.cos (5081/1024) ∧ Real.cos (5081/1024) ≤ (154339861/625000000)) ∧ ((-9690298091/10000000000) ≤ Real.sin (5081/1024) ∧ Real.sin (5081/1024) ≤ (-969029809/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp192 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 34 64 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 33 64 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt194 : ((4962793333/5000000000) ≤ Real.cos (125/1024) ∧ Real.cos (125/1024) ≤ (9925586667/10000000000)) ∧ ((1217673733/10000000000) ≤ Real.sin (125/1024) ∧ Real.sin (125/1024) ≤ (608836867/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp195 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 34 64 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 33 64 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt197 : ((712872247/5000000000) ≤ Real.cos (731/512) ∧ Real.cos (731/512) ≤ (285148899/2000000000)) ∧ ((4948920403/5000000000) ≤ Real.sin (731/512) ∧ Real.sin (731/512) ≤ (9897840807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp198 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 34 64 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 33 64 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt200 : ((-4332991039/5000000000) ≤ Real.cos (1341/512) ∧ Real.cos (1341/512) ≤ (-8665982077/10000000000)) ∧ ((2495032797/5000000000) ≤ Real.sin (1341/512) ∧ Real.sin (1341/512) ≤ (998013119/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp201 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 34 64 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 33 64 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt203 : ((-8396120781/10000000000) ≤ Real.cos (3805/1024) ∧ Real.cos (3805/1024) ≤ (-419806039/500000000)) ∧ ((-5431864859/10000000000) ≤ Real.sin (3805/1024) ∧ Real.sin (3805/1024) ≤ (-2715932429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp204 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 34 64 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 33 64 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt206 : ((90393923/5000000000) ≤ Real.cos (1211/256) ∧ Real.cos (1211/256) ≤ (180787847/10000000000)) ∧ ((-1999673131/2000000000) ≤ Real.sin (1211/256) ∧ Real.sin (1211/256) ≤ (-4999182827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp207 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 34 64 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 33 64 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt209 : ((1642264771/2000000000) ≤ Real.cos (1453/256) ∧ Real.cos (1453/256) ≤ (513207741/625000000)) ∧ ((-5707377729/10000000000) ≤ Real.sin (1453/256) ∧ Real.sin (1453/256) ≤ (-89177777/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp210 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 34 64 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 33 64 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt212 : ((4810265213/5000000000) ≤ Real.cos (283/1024) ∧ Real.cos (283/1024) ≤ (9620530427/10000000000)) ∧ ((341078123/1250000000) ≤ Real.sin (283/1024) ∧ Real.sin (283/1024) ≤ (545724997/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp213 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 34 64 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 33 64 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt215 : ((4474059979/10000000000) ≤ Real.cos (2267/2048) ∧ Real.cos (2267/2048) ≤ (223702999/500000000)) ∧ ((8943309639/10000000000) ≤ Real.sin (2267/2048) ∧ Real.sin (2267/2048) ≤ (223582741/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp216 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 34 64 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 33 64 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt218 : ((-626953473/2000000000) ≤ Real.cos (1935/1024) ∧ Real.cos (1935/1024) ≤ (-783691841/2500000000)) ∧ ((4747979401/5000000000) ≤ Real.sin (1935/1024) ∧ Real.sin (1935/1024) ≤ (9495958803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp219 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 34 64 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 33 64 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt221 : ((-4982780453/5000000000) ≤ Real.cos (1651/512) ∧ Real.cos (1651/512) ≤ (-1993112181/2000000000)) ∧ ((-829213989/10000000000) ≤ Real.sin (1651/512) ∧ Real.sin (1651/512) ≤ (-207303497/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((-8028935113/10000000000) ≤ Real.cos (2563/1024) ∧ Real.cos (2563/1024) ≤ (-1003616889/1250000000)) ∧ ((2980612393/5000000000) ≤ Real.sin (2563/1024) ∧ Real.sin (2563/1024) ≤ (5961224787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((9863316007/10000000000) ≤ Real.cos (339/2048) ∧ Real.cos (339/2048) ≤ (1232914501/1250000000)) ∧ ((51491403/312500000) ≤ Real.sin (339/2048) ∧ Real.sin (339/2048) ≤ (1647724897/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((-9963922341/10000000000) ≤ Real.cos (413/128) ∧ Real.cos (413/128) ≤ (-498196117/500000000)) ∧ ((-848676381/10000000000) ≤ Real.sin (413/128) ∧ Real.sin (413/128) ≤ (-42433819/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((13588833/16000000) ≤ Real.cos (11729/2048) ∧ Real.cos (11729/2048) ≤ (4246510313/5000000000)) ∧ ((-105581439/200000000) ≤ Real.sin (11729/2048) ∧ Real.sin (11729/2048) ≤ (-5279071949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((122022739/10000000000) ≤ Real.cos (399/256) ∧ Real.cos (399/256) ≤ (6101137/500000000)) ∧ ((4999627747/5000000000) ≤ Real.sin (399/256) ∧ Real.sin (399/256) ≤ (1999851099/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((-2423178997/2500000000) ≤ Real.cos (6943/2048) ∧ Real.cos (6943/2048) ≤ (-9692715987/10000000000)) ∧ ((-1229965121/5000000000) ≤ Real.sin (6943/2048) ∧ Real.sin (6943/2048) ≤ (-2459930241/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((722021353/2500000000) ≤ Real.cos (10251/2048) ∧ Real.cos (10251/2048) ≤ (2888085413/10000000000)) ∧ ((-478693437/500000000) ≤ Real.sin (10251/2048) ∧ Real.sin (10251/2048) ≤ (-9573868739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((1232509873/1250000000) ≤ Real.cos (343/2048) ∧ Real.cos (343/2048) ≤ (1972015797/2000000000)) ∧ ((166698603/1000000000) ≤ Real.sin (343/2048) ∧ Real.sin (343/2048) ≤ (1666986031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((191105331/2000000000) ≤ Real.cos (3021/2048) ∧ Real.cos (3021/2048) ≤ (1866263/19531250)) ∧ ((4977121879/5000000000) ≤ Real.sin (3021/2048) ∧ Real.sin (3021/2048) ≤ (9954243759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-139084973/156250000) ≤ Real.cos (5465/2048) ∧ Real.cos (5465/2048) ≤ (-8901438271/10000000000)) ∧ ((2278398379/5000000000) ≤ Real.sin (5465/2048) ∧ Real.sin (5465/2048) ≤ (4556796759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((-4056217529/5000000000) ≤ Real.cos (7713/2048) ∧ Real.cos (7713/2048) ≤ (-8112435057/10000000000)) ∧ ((-233883381/400000000) ≤ Real.sin (7713/2048) ∧ Real.sin (7713/2048) ≤ (-1461771131/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((702679089/10000000000) ≤ Real.cos (9795/2048) ∧ Real.cos (9795/2048) ≤ (70267909/1000000000)) ∧ ((-1995056311/2000000000) ≤ Real.sin (9795/2048) ∧ Real.sin (9795/2048) ≤ (-4987640777/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-9957888081/10000000000) ≤ Real.cos (3311/1024) ∧ Real.cos (3311/1024) ≤ (-124473601/125000000)) ∧ ((-229192193/2500000000) ≤ Real.sin (3311/1024) ∧ Real.sin (3311/1024) ≤ (-916768771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-8112539239/10000000000) ≤ Real.cos (5155/2048) ∧ Real.cos (5155/2048) ≤ (-4056269619/5000000000)) ∧ ((5846939977/10000000000) ≤ Real.sin (5155/2048) ∧ Real.sin (5155/2048) ≤ (2923469989/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((1228880867/1250000000) ≤ Real.cos (377/2048) ∧ Real.cos (377/2048) ≤ (9831046937/10000000000)) ∧ ((1830441513/10000000000) ≤ Real.sin (377/2048) ∧ Real.sin (377/2048) ≤ (915220757/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((-4971954307/5000000000) ≤ Real.cos (6651/2048) ∧ Real.cos (6651/2048) ≤ (-9943908613/10000000000)) ∧ ((-1057677401/10000000000) ≤ Real.sin (6651/2048) ∧ Real.sin (6651/2048) ≤ (-5288387/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((8616883727/10000000000) ≤ Real.cos (5889/1024) ∧ Real.cos (5889/1024) ≤ (538555233/625000000)) ∧ ((-5074378271/10000000000) ≤ Real.sin (5889/1024) ∧ Real.sin (5889/1024) ≤ (-507437827/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-6593833/500000000) ≤ Real.cos (811/512) ∧ Real.cos (811/512) ≤ (-131876659/10000000000)) ∧ ((9999130389/10000000000) ≤ Real.sin (811/512) ∧ Real.sin (811/512) ≤ (999913039/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((-9621837349/10000000000) ≤ Real.cos (6999/2048) ∧ Real.cos (6999/2048) ≤ (-2405459337/2500000000)) ∧ ((-340501607/1250000000) ≤ Real.sin (6999/2048) ∧ Real.sin (6999/2048) ≤ (-544802571/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((3167290383/10000000000) ≤ Real.cos (10311/2048) ∧ Real.cos (10311/2048) ≤ (197955649/625000000)) ∧ ((-4742580301/5000000000) ≤ Real.sin (10311/2048) ∧ Real.sin (10311/2048) ≤ (-9485160601/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((1225637919/1250000000) ≤ Real.cos (405/2048) ∧ Real.cos (405/2048) ≤ (9805103353/10000000000)) ∧ ((19646751/100000000) ≤ Real.sin (405/2048) ∧ Real.sin (405/2048) ≤ (1964675101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((322020319/5000000000) ≤ Real.cos (3085/2048) ∧ Real.cos (3085/2048) ≤ (644040639/10000000000)) ∧ ((9979239031/10000000000) ≤ Real.sin (3085/2048) ∧ Real.sin (3085/2048) ≤ (1247404879/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((-904572357/1000000000) ≤ Real.cos (1383/512) ∧ Real.cos (1383/512) ≤ (-9045723569/10000000000)) ∧ ((2131600637/5000000000) ≤ Real.sin (1383/512) ∧ Real.sin (1383/512) ≤ (170528051/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((-1976971057/2500000000) ≤ Real.cos (7783/2048) ∧ Real.cos (7783/2048) ≤ (-7907884227/10000000000)) ∧ ((-95638999/156250000) ≤ Real.sin (7783/2048) ∧ Real.sin (7783/2048) ≤ (-1224179187/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((1052866147/10000000000) ≤ Real.cos (9867/2048) ∧ Real.cos (9867/2048) ≤ (263216537/2500000000)) ∧ ((-9944419183/10000000000) ≤ Real.sin (9867/2048) ∧ Real.sin (9867/2048) ≤ (-4972209591/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((8685452509/10000000000) ≤ Real.cos (5903/1024) ∧ Real.cos (5903/1024) ≤ (868545251/1000000000)) ∧ ((-4956098739/10000000000) ≤ Real.sin (5903/1024) ∧ Real.sin (5903/1024) ≤ (-2478049369/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp248 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 33 64 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 32 64 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (6979/512) ≤ t) (h4 : t ≤ (13985/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6979/512) ≤ t ∧ t ≤ (13985/1024) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2418737086560679353/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (969366332014326349/102400000000000000) := imul_nn (2418737086560679353/256000000000000000) (969366332014326349/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3318749/1048576) (3338275/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6501/2048) (9763/1048576) (by norm_num) hx2
  have hc2r : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4995583383/5000000000) := cos_encl2 _ (6501/2048) (isub (-9997692533/10000000000) (-4995583383/5000000000) (imul_py (-4997323129/5000000000) (-9994213041/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-121851/400000000) (121851/400000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234107567/10000000000) := sin_encl2 _ (6501/2048) (iadd (-52529563/1250000000) (-234107567/10000000000) (imul_py (-327179127/10000000000) (-20447809/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-93057377/10000000000) (93057377/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4995583383/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-234107567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-423107283/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6620328541/10000000000) := imul_px (-423107283/625000000) (-6620328541/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-284553861/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-6204957/400000000) := imul_px (-284553861/10000000000) (-6204957/400000000) hp2 hs2 (by norm_num)
  have hS2 : (201892717/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3379671459/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-284553861/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-6204957/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3833607581304117631/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3072818571407190203/204800000000000000) := imul_nn (3833607581304117631/256000000000000000) (3072818571407190203/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (631415/262144) (639113/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (4963/2048) (3849/262144) (by norm_num) hx3
  have hc3r : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3716065983/5000000000) := cos_encl2 _ (4963/2048) (isub (-1906547359/2500000000) (-3716065983/5000000000) (imul_py (-1505913303/2000000000) (-7528754887/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-96622921/10000000000) (96622921/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6691256079/10000000000) := sin_encl2 _ (4963/2048) (iadd (6469436947/10000000000) (6691256079/10000000000) (imul_nn (6579991839/10000000000) (6580701187/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-27638723/2500000000) (27638723/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3716065983/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6691256079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-32886451/80000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1935497251/5000000000) := imul_px (-32886451/80000000) (-1935497251/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3369578873/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (360684171/1000000000) := imul_nn (3369578873/10000000000) (360684171/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-880522903/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-491323043/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (771256253/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (690343557/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4837474173124603941/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (193873266402741083/10240000000000000) := imul_nn (4837474173124603941/256000000000000000) (193873266402741083/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (48757/1048576) (87435/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (133/2048) (19339/1048576) (by norm_num) hx4
  have hc4r : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497722319/2500000000) := cos_encl2 _ (133/2048) (isub (2491313631/2500000000) (2497722319/2500000000) (imul_nn (9977223321/10000000000) (9978920479/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-11968797/10000000000) (11968797/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (832999993/10000000000) := sin_encl2 _ (133/2048) (iadd (464805011/10000000000) (832999993/10000000000) (imul_nn (162211829/2500000000) (81119711/1250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-36808461/2000000000) (36808461/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2497722319/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (832999993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1093843371/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (143151389/312500000) := imul_nn (1093843371/2500000000) (143151389/312500000) hp4 hc4 (by norm_num)
  have hi4 : (25509829/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (95483077/2500000000) := imul_nn (25509829/1250000000) (95483077/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3494850581/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (817904281/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (822275911/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3833650093/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11232267190871072493/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (450159784108066703/20480000000000000) := imul_nn (11232267190871072493/512000000000000000) (450159784108066703/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3238489/1048576) (3283367/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6369/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9985889327/10000000000) := cos_encl2 _ (6369/2048) (isub (-2000351089/2000000000) (-9985889327/10000000000) (imul_py (-9994966657/10000000000) (-1998535623/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-1697197/2500000000) (1697197/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (132781939/2500000000) := sin_encl2 _ (6369/2048) (iadd (51640289/5000000000) (132781939/2500000000) (imul_nn (317167847/10000000000) (317240487/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-213887269/10000000000) (213887269/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9985889327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (132781939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1011220227/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1920185251/5000000000) := imul_px (-1011220227/2500000000) (-1920185251/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (7943923/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (107398573/5000000000) := imul_nn (7943923/2000000000) (107398573/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-550030327/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (249150903/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3328823259/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4048447239/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12504689335736077459/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1002310247086671833/40960000000000000) := imul_nn (12504689335736077459/512000000000000000) (1002310247086671833/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5844157/1048576) (5893955/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11463/2048) (24899/1048576) (by norm_num) hx6
  have hc6r : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7888168643/10000000000) := cos_encl2 _ (11463/2048) (isub (3792574983/5000000000) (7888168643/10000000000) (imul_nn (773556857/1000000000) (7737750039/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-37604651/2500000000) (37604651/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6149082387/10000000000) := sin_encl2 _ (11463/2048) (iadd (-1629585583/2500000000) (-6149082387/10000000000) (imul_py (-6334605303/10000000000) (-791602427/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-183737029/10000000000) (183737029/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7888168643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6149082387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (32722519/125000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1439581647/5000000000) := imul_nn (32722519/125000000) (1439581647/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2379179861/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-26527289/125000000) := imul_px (-2379179861/10000000000) (-26527289/125000000) hp6 hs6 (by norm_num)
  have hS6 : (2067771193/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3128314197/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (474821699/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1926264119/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13580506930250511041/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1360677671727550647/51200000000000000) := imul_nn (13580506930250511041/512000000000000000) (1360677671727550647/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (729643/524288) (756693/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2903/2048) (13525/524288) (by norm_num) hx7
  have hc7r : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (111381391/625000000) := cos_encl2 _ (2903/2048) (isub (635854093/5000000000) (111381391/625000000) (imul_nn (1526651147/10000000000) (305431859/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-254942961/10000000000) (254942961/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480524309/2500000000) := sin_encl2 _ (2903/2048) (iadd (1968003389/2000000000) (2480524309/2500000000) (imul_nn (4939706453/5000000000) (395308051/400000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-39395961/10000000000) (39395961/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (111381391/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2480524309/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (400507197/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (119287569/2000000000) := imul_nn (400507197/10000000000) (119287569/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3098979507/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3320749/10000000) := imul_nn (3098979507/10000000000) (3320749/10000000) hp7 hs7 (by norm_num)
  have hS7 : (246827839/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1862376021/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (809724581/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5247013119/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14512422519377050079/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5816197992080993419/204800000000000000) := imul_nn (14512422519377050079/512000000000000000) (5816197992080993419/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3367849/1048576) (3425367/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3317/1024) (28759/1048576) (by norm_num) hx8
  have hc8r : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2480464623/2500000000) := cos_encl2 _ (3317/1024) (isub (-9979089269/10000000000) (-2480464623/2500000000) (imul_py (-4976172741/5000000000) (-9948602279/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-26743787/10000000000) (26743787/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-350886381/5000000000) := sin_encl2 _ (3317/1024) (iadd (-1248059891/10000000000) (-350886381/5000000000) (imul_py (-975099701/10000000000) (-121841619/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-27296019/1000000000) (27296019/1000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2480464623/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-350886381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-774538541/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2886576669/10000000000) := imul_px (-774538541/2500000000) (-2886576669/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-387478441/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-204167483/10000000000) := imul_px (-387478441/10000000000) (-204167483/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-314937887/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (838175373/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (228821529/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1260711409/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3833607581305736759/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6145637142811899467/204800000000000000) := imul_nn (3833607581305736759/128000000000000000) (6145637142811899467/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5051121/1048576) (5112079/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9925/2048) (30479/1048576) (by norm_num) hx9
  have hc9r : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (101381731/625000000) := cos_encl2 _ (9925/2048) (isub (261349871/2500000000) (101381731/625000000) (imul_nn (133347181/1000000000) (133403537/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-144036163/5000000000) (144036163/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493382743/500000000) := sin_encl2 _ (9925/2048) (iadd (-2487348621/2500000000) (-493382743/500000000) (imul_py (-396424721/400000000) (-9906431319/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-38776459/10000000000) (38776459/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (101381731/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-493382743/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (283596273/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (94264563/2000000000) := imul_nn (283596273/10000000000) (94264563/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1445457851/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2676900259/10000000000) := imul_px (-1445457851/5000000000) (-2676900259/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-346279501/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (327374547/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (385114381/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2365945377/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1606974136399891469/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3220165252553420793/102400000000000000) := imul_nn (1606974136399891469/51200000000000000) (3220165252553420793/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6556947/1048576) (6620909/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12869/2048) (31981/1048576) (by norm_num) hx10
  have hc10r : (2498798319/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000076539/5000000000) := cos_encl2 _ (12869/2048) (isub (2498798319/2500000000) (5000076539/5000000000) (imul_nn (4997673817/5000000000) (7812499/7812500) pt24.1 hd10.1 (by norm_num)) (imul_px (-77179/5000000000) (77179/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-299935909/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (19378471/625000000) := sin_encl2 _ (12869/2048) (iadd (-299935909/10000000000) (19378471/625000000) (imul_nn (1264659/2500000000) (5060991/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-60998909/2000000000) (60998909/2000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2498798319/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5000076539/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-299935909/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (19378471/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (636767591/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2738462883/10000000000) := imul_nn (636767591/2500000000) (2738462883/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-82135079/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (42453129/5000000000) := imul_px (-82135079/10000000000) (42453129/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2200790863/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4047961071/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (688093683/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (490170327/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (8367455554426645943/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6706913078019538611/204800000000000000) := imul_nn (8367455554426645943/256000000000000000) (6706913078019538611/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1331107/1048576) (1397853/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2665/2048) (33373/1048576) (by norm_num) hx11
  have hc11r : (1177312797/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1484766351/5000000000) := cos_encl2 _ (2665/2048) (isub (1177312797/5000000000) (1484766351/5000000000) (imul_nn (1330702417/5000000000) (1331376731/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-7669481/250000000) (7669481/250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4774670379/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9723717453/10000000000) := sin_encl2 _ (2665/2048) (iadd (4774670379/5000000000) (9723717453/10000000000) (imul_nn (9634088141/10000000000) (963897007/1000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-84747383/10000000000) (84747383/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1177312797/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1484766351/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4774670379/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9723717453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (56701523/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (770734883/10000000000) := imul_nn (56701523/1000000000) (770734883/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2299567991/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2523766863/10000000000) := imul_nn (2299567991/10000000000) (2523766863/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2767806093/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2409347977/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1493830837/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2487309249/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (17342163508863912677/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (6950283899459533721/204800000000000000) := imul_nn (17342163508863912677/512000000000000000) (6950283899459533721/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (321845/131072) (330443/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (637/256) (4299/131072) (by norm_num) hx12
  have hc12r : (-2035027857/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7737125823/10000000000) := cos_encl2 _ (637/256) (isub (-2035027857/2500000000) (-7737125823/10000000000) (imul_py (-7940754211/10000000000) (-49603019/62500000) pt30.1 hd12.1 (by norm_num)) (imul_px (-199357217/10000000000) (199357217/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1453619023/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (253545573/400000000) := sin_encl2 _ (637/256) (iadd (1453619023/2500000000) (253545573/400000000) (imul_nn (37968269/62500000) (6078192377/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-65111737/2500000000) (65111737/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2035027857/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-7737125823/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1453619023/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (253545573/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1005914771/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-353871481/2000000000) := imul_px (-1005914771/5000000000) (-353871481/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (332419511/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (156659549/1000000000) := imul_nn (332419511/2500000000) (156659549/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (755976551/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3049338549/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2158669859/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1635303497/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (17900781565717520421/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (717416335282241671/20480000000000000) := imul_nn (17900781565717520421/512000000000000000) (717416335282241671/20480000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1859405/524288) (1895091/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (7333/2048) (17843/524288) (by norm_num) hx13
  have hc13r : (-71847861/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1112749727/1250000000) := cos_encl2 _ (7333/2048) (isub (-71847861/78125000) (-1112749727/1250000000) (imul_py (-452594153/500000000) (-2261660241/2500000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-36160787/2500000000) (36160787/2500000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2279084271/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3939584989/10000000000) := sin_encl2 _ (7333/2048) (iadd (-2279084271/5000000000) (-3939584989/10000000000) (imul_py (-212505371/500000000) (-4247646111/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-154030561/5000000000) (154030561/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-71847861/78125000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1112749727/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2279084271/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3939584989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1086428109/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-970629201/5000000000) := imul_px (-1086428109/5000000000) (-970629201/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-538477499/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-429552591/5000000000) := imul_px (-538477499/5000000000) (-429552591/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1416879667/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1108080147/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (40504809/125000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2841054403/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (230224763792229241/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (922680418867047143/25600000000000000) := imul_nn (230224763792229241/6400000000000000) (922680418867047143/25600000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4777661/1048576) (4851011/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (9403/2048) (36675/1048576) (by norm_num) hx14
  have hc14r : (-1555046909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-171981877/2000000000) := cos_encl2 _ (9403/2048) (isub (-1555046909/10000000000) (-171981877/2000000000) (imul_py (-150980943/1250000000) (-965687/8000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-69439873/2000000000) (69439873/2000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9969032893/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4939234851/5000000000) := sin_encl2 _ (9403/2048) (iadd (-9969032893/10000000000) (-4939234851/5000000000) (imul_py (-992678721/1000000000) (-1984143077/2000000000) pt36.2 hd14.1 (by norm_num)) (imul_nx (-42245683/10000000000) (42245683/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-1555046909/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-171981877/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9969032893/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4939234851/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-176204419/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-22431009/1250000000) := imul_px (-176204419/5000000000) (-22431009/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-564802141/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2061464119/10000000000) := imul_px (-564802141/2500000000) (-2061464119/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-353857701/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (37145283/400000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (245294039/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (3620644687/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-406276533/10000000000) (774063721/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (3343568551/2500000000) (49447964793/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-1233430933/2500000000) (-157017063/625000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (8034273939/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (23854877753/5000000000) := iadd (8034273939/10000000000) (23854877753/5000000000) (iadd (12967997671/10000000000) (25111014257/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1510223373/625000000) (6341269321/5000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-1584032051/10000000000) (-398602813/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-3953614987/1250000000) (-14430248833/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (5095526511/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (45895490589/10000000000) := isub (5095526511/10000000000) (45895490589/10000000000) (isub (-4752994231/2000000000) (14266570693/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (72900779/10000000000) (154178867/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-30854523211/10000000000) (-3512440939/1250000000) hT hi14 (by norm_num)
  have hY := iadd (-961925701/312500000) (-5589069729/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-300807959/625000000) (-1223015717/5000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (418734899/5000000000) (988403747/10000000000) hM hi14 (by norm_num)
  have hYI := isub (-5801331091/10000000000) (-205218827/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-133/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-373559206009/2000000000) (-93014421463/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (8519287109/5000000000) (5121459961/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (33382517199/10000000000) (65822782857/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-5785223103/10000000000) (-1756220469/5000000000) hwi hi14 (by norm_num)
  have hZ := iadd (1724830881/625000000) (62310341919/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-902423877/10000000000) (-305753929/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (383491784791/10000000000) (421974078689/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-211438251283/5000000000) (-2398734617/62500000) g3 g4 (by norm_num)
  have hPR2 : (5542804467/2500000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (12694292323/2000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4220155087/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (181686121/39062500) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5542804467/2500000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4220155087/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (9/16) (19/32) (13985/1024) (3802097/16777216) (5542804467/2500000000) (4220155087/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (13985/1024) ≤ t) (h4 : t ≤ (3503/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13985/1024) ≤ t ∧ t ≤ (3503/256) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp40 rp41 h1 h2
  have hx2r : (969366332011781079/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1214047286752300751/128000000000000000) := imul_nn (969366332011781079/102400000000000000) (1214047286752300751/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (417229/131072) (419635/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3269/1024) (1203/131072) (by norm_num) hx2
  have hc2r : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9982024321/10000000000) := cos_encl2 _ (3269/1024) (isub (-9991764171/10000000000) (-9982024321/10000000000) (imul_py (-2496776143/2500000000) (-124833549/125000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-4659599/10000000000) (4659599/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-207999303/5000000000) := sin_encl2 _ (3269/1024) (iadd (-599346511/10000000000) (-207999303/5000000000) (imul_py (-507683251/10000000000) (-253830933/5000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-4583163/500000000) (4583163/500000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9982024321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-207999303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1691425567/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6686295291/10000000000) := imul_px (-1691425567/2500000000) (-6686295291/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-101458561/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-69662461/2500000000) := imul_px (-101458561/2500000000) (-69662461/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (808574433/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3313704709/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-101458561/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-69662461/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp43 rp44 h1 h2
  have hx3r : (1536409285701048433/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3848438847207503497/256000000000000000) := imul_nn (1536409285701048433/102400000000000000) (3848438847207503497/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1278017/524288) (1293247/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2511/1024) (7615/524288) (by norm_num) hx3
  have hc3r : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-762279153/1000000000) := cos_encl2 _ (2511/1024) (isub (-1561677609/2000000000) (-762279153/1000000000) (imul_py (-771599673/1000000000) (-1543036569/2000000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-18478263/2000000000) (18478263/2000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (809144383/1250000000) := sin_encl2 _ (2511/1024) (iadd (3124171363/5000000000) (809144383/1250000000) (imul_nn (6360413411/10000000000) (6361084379/10000000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-22414137/2000000000) (22414137/2000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-762279153/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (809144383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-105225459/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-807808037/2000000000) := imul_px (-105225459/250000000) (-807808037/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1655384859/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1744638481/5000000000) := imul_nn (1655384859/5000000000) (1744638481/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-243680157/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-181333869/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1452467737/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1605313559/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp46 rp47 h1 h2
  have hx4r : (1938732664024862763/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (242809457350304617/12800000000000000) := imul_nn (1938732664024862763/102400000000000000) (242809457350304617/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (87229/1048576) (125763/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (13/128) (19267/1048576) (by norm_num) hx4
  have hc4r : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (996709909/1000000000) := cos_encl2 _ (13/128) (isub (9928160729/10000000000) (996709909/1000000000) (imul_nn (155418597/156250000) (9948469611/10000000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-18629479/10000000000) (18629479/10000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196677471/10000000000) := sin_encl2 _ (13/128) (iadd (415455569/5000000000) (1196677471/10000000000) (imul_nn (1013708727/10000000000) (506939941/5000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-182797589/10000000000) (182797589/10000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (996709909/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1196677471/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1113634647/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1142484149/2500000000) := imul_nn (1113634647/2500000000) (1142484149/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (186405409/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (274339611/5000000000) := imul_nn (186405409/5000000000) (274339611/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (86995449/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (24028757/62500000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (819436573/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (187965317/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp49 rp50 h1 h2
  have hx5r : (4501597841075568099/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (563786100725976997/25600000000000000) := imul_nn (4501597841075568099/204800000000000000) (563786100725976997/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1641493/524288) (1663979/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (807/256) (11243/524288) (by norm_num) hx5
  have hc5r : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9994817457/10000000000) := cos_encl2 _ (807/256) (isub (-2500431883/2500000000) (-9994817457/10000000000) (imul_py (-2499855519/2500000000) (-9997122913/10000000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-144091/625000000) (144091/625000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53473321/5000000000) := sin_encl2 _ (807/256) (iadd (-321939707/10000000000) (53473321/5000000000) (imul_py (-107508893/10000000000) (-26871043/2500000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-107215407/5000000000) (107215407/5000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9994817457/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (53473321/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-202243481/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3941692099/10000000000) := imul_px (-202243481/500000000) (-3941692099/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-65098961/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (43251051/10000000000) := imul_px (-65098961/5000000000) (43251051/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-28252583/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-97090979/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (314754837/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3802557391/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (5011551235428257437/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1255306684141798867/51200000000000000) := imul_nn (5011551235428257437/204800000000000000) (1255306684141798867/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2946973/524288) (2971747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1445/256) (12387/524288) (by norm_num) hx6
  have hc6r : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8169828381/10000000000) := cos_encl2 _ (1445/256) (isub (1577181431/2000000000) (8169828381/10000000000) (imul_nn (1605349463/2000000000) (8028988221/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-880251/62500000) (880251/62500000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5769793983/10000000000) := sin_encl2 _ (1445/256) (iadd (-1537712191/2500000000) (-5769793983/10000000000) (imul_py (-2980576629/5000000000) (-5959489489/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-94847753/5000000000) (94847753/5000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8169828381/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5769793983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2798870161/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1490984223/5000000000) := imul_nn (2798870161/10000000000) (1490984223/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-56126139/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1023909101/5000000000) := imul_px (-56126139/250000000) (-1023909101/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2233818501/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2884877467/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (90250281/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1754739189/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp55 rp56 h1 h2
  have hx7r : (5442710686905098063/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1704130813035970653/64000000000000000) := imul_nn (5442710686905098063/204800000000000000) (1704130813035970653/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (756543/524288) (783553/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (47/32) (13505/524288) (by norm_num) hx7
  have hc7r : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1274940509/10000000000) := cos_encl2 _ (47/32) (isub (76210773/1000000000) (1274940509/10000000000) (imul_nn (50917757/500000000) (1018693099/10000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-25624741/1000000000) (25624741/1000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9974218159/10000000000) := sin_encl2 _ (47/32) (iadd (4959218671/5000000000) (9974218159/10000000000) (imul_nn (9944677597/10000000000) (621748619/625000000) pt54.2 hd7.1 (by norm_num)) (imul_px (-5248051/2000000000) (5248051/2000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1274940509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9974218159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (247425171/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (106674963/2500000000) := imul_nn (247425171/10000000000) (106674963/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (80502761/250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (208637059/625000000) := imul_nn (80502761/250000000) (208637059/625000000) hp7 hs7 (by norm_num)
  have hS7 : (310155459/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3311577319/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (16490453/40000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5092932133/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp58 rp59 h1 h2
  have hx8r : (5816197992075886097/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7284283720507586681/256000000000000000) := imul_nn (5816197992075886097/204800000000000000) (7284283720507586681/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3425061/1048576) (3482843/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3373/1024) (28891/1048576) (by norm_num) hx8
  have hc8r : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7686407/7812500) := cos_encl2 _ (3373/1024) (isub (-9925982573/10000000000) (-7686407/7812500) (imul_py (-9884167649/10000000000) (-2470103971/2500000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-10453731/2500000000) (10453731/2500000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-622364479/5000000000) := sin_encl2 _ (3373/1024) (iadd (-1789974143/10000000000) (-622364479/5000000000) (imul_py (-1517639579/10000000000) (-758531761/5000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-68083641/2500000000) (68083641/2500000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7686407/7812500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-622364479/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1540833207/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1478441729/5000000000) := imul_px (-1540833207/5000000000) (-1478441729/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-138930911/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-374089617/10000000000) := imul_px (-138930911/2500000000) (-374089617/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-300211371/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (354693861/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1783444803/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1179710629/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp61 rp62 h1 h2
  have hx9r : (1536409285701697337/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7696877694411899833/256000000000000000) := imul_nn (1536409285701697337/51200000000000000) (7696877694411899833/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5112069/1048576) (5172987/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2511/512) (30459/1048576) (by norm_num) hx9
  have hc9r : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2192468179/10000000000) := cos_encl2 _ (2511/512) (isub (202671169/1250000000) (2192468179/10000000000) (imul_nn (1906516423/10000000000) (476830277/2500000000) pt60.1 hd9.1 (by norm_num)) (imul_nx (-285147071/10000000000) (285147071/10000000000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-487843799/500000000) := sin_encl2 _ (2511/512) (iadd (-9871825051/10000000000) (-487843799/500000000) (imul_py (-2454105313/2500000000) (-9812279779/10000000000) pt60.2 hd9.1 (by norm_num)) (imul_px (-55403799/10000000000) (55403799/10000000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2192468179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-487843799/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (91041679/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (637047883/10000000000) := imul_nn (91041679/2000000000) (637047883/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-114735079/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-684824197/2500000000) := imul_px (-114735079/400000000) (-684824197/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-145214347/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (61983859/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (698512631/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15465201/78125000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (644033050510172867/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4032977790380633907/128000000000000000) := imul_nn (644033050510172867/20480000000000000) (4032977790380633907/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (32501/1048576) (96523/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (63/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999925187/5000000000) := cos_encl2 _ (63/1024) (isub (311176851/312500000) (4999925187/5000000000) (imul_nn (9976429303/10000000000) (9981080303/10000000000) pt63.1 hd10.1 (by norm_num)) (imul_px (-18770071/10000000000) (18770071/10000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (919549429/10000000000) := sin_encl2 _ (63/1024) (iadd (38732089/1250000000) (919549429/10000000000) (imul_nn (76819977/1250000000) (24593853/400000000) pt63.2 hd10.1 (by norm_num)) (imul_px (-2380493/78125000) (2380493/78125000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4999925187/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (919549429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1315230963/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (273837999/1000000000) := imul_nn (1315230963/5000000000) (273837999/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (81853201/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (15738209/625000000) := imul_nn (81853201/10000000000) (15738209/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2485247579/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1865060867/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (97545729/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (139459817/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp67 rp68 h1 h2
  have hx11r : (3353456539007211449/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8399827140615818289/256000000000000000) := imul_nn (3353456539007211449/102400000000000000) (8399827140615818289/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1397343/1048576) (1463713/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1397/1024) (33185/1048576) (by norm_num) hx11
  have hc11r : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2360482803/10000000000) := cos_encl2 _ (1397/1024) (isub (173995457/1000000000) (2360482803/10000000000) (imul_nn (409941039/2000000000) (1025366089/5000000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-495601/16000000) (495601/16000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9852367271/10000000000) := sin_encl2 _ (1397/1024) (iadd (9717663983/10000000000) (9852367271/10000000000) (imul_nn (1222820613/1250000000) (195749327/200000000) pt66.2 hd11.1 (by norm_num)) (imul_px (-64900921/10000000000) (64900921/10000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2360482803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9852367271/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (86998641/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (122531497/2000000000) := imul_nn (86998641/2000000000) (122531497/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2429441481/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1278578803/5000000000) := imul_nn (2429441481/10000000000) (1278578803/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (182515049/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4342779219/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3209807313/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2394257339/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp70 rp71 h1 h2
  have hx12r : (6950283899454415211/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8704627994210492179/256000000000000000) := imul_nn (6950283899454415211/204800000000000000) (8704627994210492179/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2643343/1048576) (2712177/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2615/1024) (34417/1048576) (by norm_num) hx12
  have hc12r : (-8503207507/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1626931417/2000000000) := cos_encl2 _ (2615/1024) (isub (-8503207507/10000000000) (-1626931417/2000000000) (imul_py (-4160586723/5000000000) (-4158345573/5000000000) pt69.1 hd12.1 (by norm_num)) (imul_px (-182034061/10000000000) (182034061/10000000000) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5269886037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5819118701/10000000000) := sin_encl2 _ (2615/1024) (iadd (5269886037/10000000000) (5819118701/10000000000) (imul_nn (277150433/500000000) (2772998039/5000000000) pt69.2 hd12.1 (by norm_num)) (imul_nx (-273122623/10000000000) (273122623/10000000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8503207507/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1626931417/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5269886037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5819118701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2101568783/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1933914789/10000000000) := imul_px (-2101568783/10000000000) (-1933914789/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (626425333/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (22471811/156250000) := imul_nn (626425333/5000000000) (22471811/156250000) hp12 hs12 (by norm_num)
  have hS12 : (818672001/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (240886443/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4462657979/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3113355291/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1053878189/10000000000) (-1381509/40000000) hM hS12 (by norm_num)
  have e2 := imul_nn (6094753109/1000000000) (85203778003/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-6304706349/2500000000) (-5801744367/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (6934965501/2000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (12330284657/2000000000) := iadd (6934965501/2000000000) (12330284657/2000000000) (iadd (59893652901/10000000000) (84858400753/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5590394499/5000000000) (32961922259/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-68104647/250000000) (-941341917/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (1879275999/1250000000) (67415433/39062500) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-65544969/156250000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (20651900147/10000000000) := isub (-65544969/156250000) (20651900147/10000000000) (isub (204116763/156250000) (35686108139/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (815870301/10000000000) (919436343/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (8555232697/5000000000) (4919922121/2500000000) hT hi12 (by norm_num)
  have hY := iadd (3585267139/2000000000) (20599124827/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5751402693/2000000000) (-1056476497/400000000) hT hr12 (by norm_num)
  have v2 := imul_py (-157302677/2500000000) (-264273187/5000000000) hM hi12 (by norm_num)
  have hYI := isub (-28228467091/10000000000) (-25782701717/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-259/1024) (-243/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-937468338013/5000000000) (-1867571420669/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17071533203/10000000000) (4276123047/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (180586199497/5000000000) (98507709711/2500000000) hw hr12 (by norm_num)
  have g2 := imul_nn (1069404087/5000000000) (1537475663/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (1419184403/39062500) (39710579017/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2246641677/5000000000) (-3301489053/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-67413156193/2500000000) (-116989404909/5000000000) hw hi12 (by norm_num)
  have hZI := isub (3585711351/156250000) (266351135719/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5379651917/2000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (55445934537/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10290122331/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (18307897179/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5379651917/2000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10290122331/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (9/16) (37/64) (3503/256) (4146491/16777216) (5379651917/2000000000) (10290122331/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (13985/1024) ≤ t) (h4 : t ≤ (3503/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13985/1024) ≤ t ∧ t ≤ (3503/256) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp72 rp73 h1 h2
  have hx2r : (969366332011781079/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1214047286752300751/128000000000000000) := imul_nn (969366332011781079/102400000000000000) (1214047286752300751/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (417229/131072) (419635/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3269/1024) (1203/131072) (by norm_num) hx2
  have hc2r : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9982024321/10000000000) := cos_encl2 _ (3269/1024) (isub (-9991764171/10000000000) (-9982024321/10000000000) (imul_py (-2496776143/2500000000) (-124833549/125000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-4659599/10000000000) (4659599/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-207999303/5000000000) := sin_encl2 _ (3269/1024) (iadd (-599346511/10000000000) (-207999303/5000000000) (imul_py (-507683251/10000000000) (-253830933/5000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-4583163/500000000) (4583163/500000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9982024321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-207999303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1673205587/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6614270591/10000000000) := imul_px (-1673205587/2500000000) (-6614270591/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-401462611/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-27564823/1000000000) := imul_px (-401462611/10000000000) (-27564823/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (826794413/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3385729409/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-401462611/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-27564823/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp74 rp75 h1 h2
  have hx3r : (1536409285701048433/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3848438847207503497/256000000000000000) := imul_nn (1536409285701048433/102400000000000000) (3848438847207503497/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1278017/524288) (1293247/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2511/1024) (7615/524288) (by norm_num) hx3
  have hc3r : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-762279153/1000000000) := cos_encl2 _ (2511/1024) (isub (-1561677609/2000000000) (-762279153/1000000000) (imul_py (-771599673/1000000000) (-1543036569/2000000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-18478263/2000000000) (18478263/2000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (809144383/1250000000) := sin_encl2 _ (2511/1024) (iadd (3124171363/5000000000) (809144383/1250000000) (imul_nn (6360413411/10000000000) (6361084379/10000000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-22414137/2000000000) (22414137/2000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-762279153/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (809144383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4137383361/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-397029873/1000000000) := imul_px (-4137383361/10000000000) (-397029873/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (3254422883/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (685978307/2000000000) := imul_nn (3254422883/10000000000) (685978307/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-830205709/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-584569321/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (178310017/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (630848661/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp76 rp77 h1 h2
  have hx4r : (1938732664024862763/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (242809457350304617/12800000000000000) := imul_nn (1938732664024862763/102400000000000000) (242809457350304617/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (87229/1048576) (125763/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (13/128) (19267/1048576) (by norm_num) hx4
  have hc4r : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (996709909/1000000000) := cos_encl2 _ (13/128) (isub (9928160729/10000000000) (996709909/1000000000) (imul_nn (155418597/156250000) (9948469611/10000000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-18629479/10000000000) (18629479/10000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196677471/10000000000) := sin_encl2 _ (13/128) (iadd (415455569/5000000000) (1196677471/10000000000) (imul_nn (1013708727/10000000000) (506939941/5000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-182797589/10000000000) (182797589/10000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (996709909/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1196677471/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (174363479/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4472012311/10000000000) := imul_nn (174363479/400000000) (4472012311/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (45602781/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (536922161/10000000000) := imul_nn (45602781/1250000000) (536922161/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1764440633/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (388744299/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (80444563/250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1845582733/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp78 rp79 h1 h2
  have hx5r : (4501597841075568099/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (563786100725976997/25600000000000000) := imul_nn (4501597841075568099/204800000000000000) (563786100725976997/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1641493/524288) (1663979/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (807/256) (11243/524288) (by norm_num) hx5
  have hc5r : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9994817457/10000000000) := cos_encl2 _ (807/256) (isub (-2500431883/2500000000) (-9994817457/10000000000) (imul_py (-2499855519/2500000000) (-9997122913/10000000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-144091/625000000) (144091/625000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53473321/5000000000) := sin_encl2 _ (807/256) (iadd (-321939707/10000000000) (53473321/5000000000) (imul_py (-107508893/10000000000) (-26871043/2500000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-107215407/5000000000) (107215407/5000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9994817457/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (53473321/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3944420231/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-48047551/125000000) := imul_px (-3944420231/10000000000) (-48047551/125000000) hp5 hc5 (by norm_num)
  have hi5 : (-15870577/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (10544241/2500000000) := imul_px (-15870577/1250000000) (10544241/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-83107793/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4363891/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (193176119/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (373334243/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp80 rp81 h1 h2
  have hx6r : (5011551235428257437/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1255306684141798867/51200000000000000) := imul_nn (5011551235428257437/204800000000000000) (1255306684141798867/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2946973/524288) (2971747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1445/256) (12387/524288) (by norm_num) hx6
  have hc6r : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8169828381/10000000000) := cos_encl2 _ (1445/256) (isub (1577181431/2000000000) (8169828381/10000000000) (imul_nn (1605349463/2000000000) (8028988221/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-880251/62500000) (880251/62500000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5769793983/10000000000) := sin_encl2 _ (1445/256) (iadd (-1537712191/2500000000) (-5769793983/10000000000) (imul_py (-2980576629/5000000000) (-5959489489/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-94847753/5000000000) (94847753/5000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8169828381/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5769793983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2721599419/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1449821031/5000000000) := imul_nn (2721599419/10000000000) (1449821031/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-17055189/78125000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-995641189/5000000000) := imul_px (-17055189/78125000) (-995641189/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1153030227/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (735820243/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (56734607/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (435515013/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp82 rp83 h1 h2
  have hx7r : (5442710686905098063/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1704130813035970653/64000000000000000) := imul_nn (5442710686905098063/204800000000000000) (1704130813035970653/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (756543/524288) (783553/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (47/32) (13505/524288) (by norm_num) hx7
  have hc7r : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1274940509/10000000000) := cos_encl2 _ (47/32) (isub (76210773/1000000000) (1274940509/10000000000) (imul_nn (50917757/500000000) (1018693099/10000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-25624741/1000000000) (25624741/1000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9974218159/10000000000) := sin_encl2 _ (47/32) (iadd (4959218671/5000000000) (9974218159/10000000000) (imul_nn (9944677597/10000000000) (621748619/625000000) pt54.2 hd7.1 (by norm_num)) (imul_px (-5248051/2000000000) (5248051/2000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1274940509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9974218159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (30001933/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (206960677/5000000000) := imul_nn (30001933/1250000000) (206960677/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (195229809/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (80955579/250000000) := imul_nn (195229809/625000000) (80955579/250000000) hp7 hs7 (by norm_num)
  have hS7 : (1273037959/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1678601163/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3936944/9765625) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1245070803/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp84 rp85 h1 h2
  have hx8r : (5816197992075886097/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7284283720507586681/256000000000000000) := imul_nn (5816197992075886097/204800000000000000) (7284283720507586681/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3425061/1048576) (3482843/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3373/1024) (28891/1048576) (by norm_num) hx8
  have hc8r : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7686407/7812500) := cos_encl2 _ (3373/1024) (isub (-9925982573/10000000000) (-7686407/7812500) (imul_py (-9884167649/10000000000) (-2470103971/2500000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-10453731/2500000000) (10453731/2500000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-622364479/5000000000) := sin_encl2 _ (3373/1024) (iadd (-1789974143/10000000000) (-622364479/5000000000) (imul_py (-1517639579/10000000000) (-758531761/5000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-68083641/2500000000) (68083641/2500000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7686407/7812500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-622364479/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2983148001/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-715588617/2500000000) := imul_px (-2983148001/10000000000) (-715588617/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-537957603/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-362130297/10000000000) := imul_px (-537957603/10000000000) (-362130297/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-437072083/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (247423929/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3493473053/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (923630583/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp86 rp87 h1 h2
  have hx9r : (1536409285701697337/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7696877694411899833/256000000000000000) := imul_nn (1536409285701697337/51200000000000000) (7696877694411899833/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5112069/1048576) (5172987/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2511/512) (30459/1048576) (by norm_num) hx9
  have hc9r : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2192468179/10000000000) := cos_encl2 _ (2511/512) (isub (202671169/1250000000) (2192468179/10000000000) (imul_nn (1906516423/10000000000) (476830277/2500000000) pt60.1 hd9.1 (by norm_num)) (imul_nx (-285147071/10000000000) (285147071/10000000000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-487843799/500000000) := sin_encl2 _ (2511/512) (iadd (-9871825051/10000000000) (-487843799/500000000) (imul_py (-2454105313/2500000000) (-9812279779/10000000000) pt60.2 hd9.1 (by norm_num)) (imul_px (-55403799/10000000000) (55403799/10000000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2192468179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-487843799/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (87969109/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (615548197/10000000000) := imul_nn (87969109/2000000000) (615548197/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2771572317/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-661712033/2500000000) := imul_px (-2771572317/10000000000) (-661712033/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1386731/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (222079211/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (11279699/156250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1971304783/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp88 rp89 h1 h2
  have hx10r : (644033050510172867/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4032977790380633907/128000000000000000) := imul_nn (644033050510172867/20480000000000000) (4032977790380633907/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (32501/1048576) (96523/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (63/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999925187/5000000000) := cos_encl2 _ (63/1024) (isub (311176851/312500000) (4999925187/5000000000) (imul_nn (9976429303/10000000000) (9981080303/10000000000) pt63.1 hd10.1 (by norm_num)) (imul_px (-18770071/10000000000) (18770071/10000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (919549429/10000000000) := sin_encl2 _ (63/1024) (iadd (38732089/1250000000) (919549429/10000000000) (imul_nn (76819977/1250000000) (24593853/400000000) pt63.2 hd10.1 (by norm_num)) (imul_px (-2380493/78125000) (2380493/78125000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4999925187/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (919549429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2537505581/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2641610317/10000000000) := imul_nn (2537505581/10000000000) (2641610317/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (78960639/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (242912761/10000000000) := imul_nn (78960639/10000000000) (242912761/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2540279043/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (938001593/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (6406891/80000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (276777193/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp90 rp91 h1 h2
  have hx11r : (3353456539007211449/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8399827140615818289/256000000000000000) := imul_nn (3353456539007211449/102400000000000000) (8399827140615818289/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1397343/1048576) (1463713/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1397/1024) (33185/1048576) (by norm_num) hx11
  have hc11r : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2360482803/10000000000) := cos_encl2 _ (1397/1024) (isub (173995457/1000000000) (2360482803/10000000000) (imul_nn (409941039/2000000000) (1025366089/5000000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-495601/16000000) (495601/16000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9852367271/10000000000) := sin_encl2 _ (1397/1024) (iadd (9717663983/10000000000) (9852367271/10000000000) (imul_nn (1222820613/1250000000) (195749327/200000000) pt66.2 hd11.1 (by norm_num)) (imul_px (-64900921/10000000000) (64900921/10000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2360482803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9852367271/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (3273413/78125000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (118025519/2000000000) := imul_nn (3273413/78125000) (118025519/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (292512719/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2463120593/10000000000) := imul_nn (292512719/1250000000) (2463120593/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2959275907/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4342133967/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3140963127/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4677338137/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-228979721/1250000000) (-1202205837/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (42896845049/10000000000) (64002794899/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (36007543/78125000) (1298280709/2000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (9134794557/2000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (69291992607/10000000000) := iadd (9134794557/2000000000) (69291992607/10000000000) (iadd (41065007281/10000000000) (31400294531/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20207750761/5000000000) (59415997213/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-1973252027/10000000000) (-127601627/1000000000) hM hI11 (by norm_num)
  have f3 := icmul (3217639909/1250000000) (27094326523/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (14597191269/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (2228008123/625000000) := isub (14597191269/10000000000) (2228008123/625000000) (isub (1302859931/312500000) (1534731231/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-3112001/125000000) (-42554369/2500000000) hM hr11 (by norm_num)
  have u2 := imul_nn (15979649903/5000000000) (2106521347/625000000) hT hi11 (by norm_num)
  have hY := iadd (15855169863/5000000000) (8383531019/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (57223351/100000000) (8075066271/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-1039129001/10000000000) (-29708323/312500000) hM hi11 (by norm_num)
  have hYI := isub (1668250359/2500000000) (1139274409/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-468728065491/2500000000) (-933773503303/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (21339416503/10000000000) (12828369141/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-110643746399/10000000000) (-39124816957/5000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (2496820297/5000000000) (3159782021/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-21130021161/2000000000) (-4495629367/625000000) g1 g2 (by norm_num)
  have g3 := imul_nn (894114859/10000000000) (757037463/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-115453375063/2500000000) (-43702500221/1000000000) hw hi11 (by norm_num)
  have hZI := isub (437919117069/10000000000) (231663787589/5000000000) g3 g4 (by norm_num)
  have hPR2 : (28106531157/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (52891897973/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13357662701/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (17910843319/5000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (28106531157/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (13357662701/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (37/64) (19/32) (3503/256) (4194353/16777216) (28106531157/10000000000) (13357662701/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (6979/512) ≤ t) (h4 : t ≤ (13985/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6979/512) ≤ t ∧ t ≤ (13985/1024) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp92 rp93 h1 h2
  have hx2r : (2418737086560679353/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (969366332014326349/102400000000000000) := imul_nn (2418737086560679353/256000000000000000) (969366332014326349/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3318749/1048576) (3338275/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6501/2048) (9763/1048576) (by norm_num) hx2
  have hc2r : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4995583383/5000000000) := cos_encl2 _ (6501/2048) (isub (-9997692533/10000000000) (-4995583383/5000000000) (imul_py (-4997323129/5000000000) (-9994213041/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-121851/400000000) (121851/400000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234107567/10000000000) := sin_encl2 _ (6501/2048) (iadd (-52529563/1250000000) (-234107567/10000000000) (imul_py (-327179127/10000000000) (-20447809/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-93057377/10000000000) (93057377/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4995583383/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-234107567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6624655613/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6478468543/10000000000) := imul_px (-6624655613/10000000000) (-6478468543/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-55691293/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-151799939/10000000000) := imul_px (-55691293/2000000000) (-151799939/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3375344387/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3521531457/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-55691293/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-151799939/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp94 rp95 h1 h2
  have hx3r : (3833607581304117631/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3072818571407190203/204800000000000000) := imul_nn (3833607581304117631/256000000000000000) (3072818571407190203/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (631415/262144) (639113/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (4963/2048) (3849/262144) (by norm_num) hx3
  have hc3r : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3716065983/5000000000) := cos_encl2 _ (4963/2048) (isub (-1906547359/2500000000) (-3716065983/5000000000) (imul_py (-1505913303/2000000000) (-7528754887/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-96622921/10000000000) (96622921/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6691256079/10000000000) := sin_encl2 _ (4963/2048) (iadd (6469436947/10000000000) (6691256079/10000000000) (imul_nn (6579991839/10000000000) (6580701187/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-27638723/2500000000) (27638723/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3716065983/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6691256079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3972070789/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3740352001/10000000000) := imul_px (-3972070789/10000000000) (-3740352001/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3255858687/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (139404577/400000000) := imul_nn (3255858687/10000000000) (139404577/400000000) hp3 hs3 (by norm_num)
  have hS3 : (-298363201/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-3419071/156250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1488701111/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1666657243/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp96 rp97 h1 h2
  have hx4r : (4837474173124603941/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (193873266402741083/10240000000000000) := imul_nn (4837474173124603941/256000000000000000) (193873266402741083/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (48757/1048576) (87435/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (133/2048) (19339/1048576) (by norm_num) hx4
  have hc4r : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497722319/2500000000) := cos_encl2 _ (133/2048) (isub (2491313631/2500000000) (2497722319/2500000000) (imul_nn (9977223321/10000000000) (9978920479/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-11968797/10000000000) (11968797/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (832999993/10000000000) := sin_encl2 _ (133/2048) (iadd (464805011/10000000000) (832999993/10000000000) (imul_nn (162211829/2500000000) (81119711/1250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-36808461/2000000000) (36808461/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2497722319/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (832999993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4189871979/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4386631731/10000000000) := imul_nn (4189871979/10000000000) (4386631731/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (195426367/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (91434909/2500000000) := imul_nn (195426367/10000000000) (91434909/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3593145577/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4167811187/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3172828589/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1849527061/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp98 rp99 h1 h2
  have hx5r : (11232267190871072493/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (450159784108066703/20480000000000000) := imul_nn (11232267190871072493/512000000000000000) (450159784108066703/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3238489/1048576) (3283367/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6369/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9985889327/10000000000) := cos_encl2 _ (6369/2048) (isub (-2000351089/2000000000) (-9985889327/10000000000) (imul_py (-9994966657/10000000000) (-1998535623/2000000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-1697197/2500000000) (1697197/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (132781939/2500000000) := sin_encl2 _ (6369/2048) (iadd (51640289/5000000000) (132781939/2500000000) (imul_nn (317167847/10000000000) (317240487/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-213887269/10000000000) (213887269/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9985889327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (132781939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3846475271/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-365199633/1000000000) := imul_px (-3846475271/10000000000) (-365199633/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (37771327/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (204261121/10000000000) := imul_nn (37771327/10000000000) (204261121/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-126664847/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (515814857/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (802649979/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3903315243/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp100 rp101 h1 h2
  have hx6r : (12504689335736077459/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1002310247086671833/40960000000000000) := imul_nn (12504689335736077459/512000000000000000) (1002310247086671833/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5844157/1048576) (5893955/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11463/2048) (24899/1048576) (by norm_num) hx6
  have hc6r : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7888168643/10000000000) := cos_encl2 _ (11463/2048) (isub (3792574983/5000000000) (7888168643/10000000000) (imul_nn (773556857/1000000000) (7737750039/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-37604651/2500000000) (37604651/2500000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6149082387/10000000000) := sin_encl2 _ (11463/2048) (iadd (-1629585583/2500000000) (-6149082387/10000000000) (imul_py (-6334605303/10000000000) (-791602427/1250000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-183737029/10000000000) (183737029/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7888168643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6149082387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (309406511/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (136119113/500000000) := imul_nn (309406511/1250000000) (136119113/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-449924953/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2006622029/10000000000) := imul_px (-449924953/2000000000) (-2006622029/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1110961197/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3238197117/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (960975151/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (948346607/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp102 rp103 h1 h2
  have hx7r : (13580506930250511041/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1360677671727550647/51200000000000000) := imul_nn (13580506930250511041/512000000000000000) (1360677671727550647/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (729643/524288) (756693/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2903/2048) (13525/524288) (by norm_num) hx7
  have hc7r : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (111381391/625000000) := cos_encl2 _ (2903/2048) (isub (635854093/5000000000) (111381391/625000000) (imul_nn (1526651147/10000000000) (305431859/2000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-254942961/10000000000) (254942961/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480524309/2500000000) := sin_encl2 _ (2903/2048) (iadd (1968003389/2000000000) (2480524309/2500000000) (imul_nn (4939706453/5000000000) (395308051/400000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-39395961/10000000000) (39395961/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (111381391/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2480524309/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (47109769/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (2806247/50000000) := imul_nn (47109769/1250000000) (2806247/50000000) hp7 hc7 (by norm_num)
  have hi7 : (1458073261/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (390604067/1250000000) := imul_nn (1458073261/5000000000) (390604067/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1299400273/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3799446517/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3877121673/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (20086103/40000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp104 rp105 h1 h2
  have hx8r : (14512422519377050079/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5816197992080993419/204800000000000000) := imul_nn (14512422519377050079/512000000000000000) (5816197992080993419/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3367849/1048576) (3425367/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3317/1024) (28759/1048576) (by norm_num) hx8
  have hc8r : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2480464623/2500000000) := cos_encl2 _ (3317/1024) (isub (-9979089269/10000000000) (-2480464623/2500000000) (imul_py (-4976172741/5000000000) (-9948602279/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-26743787/10000000000) (26743787/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-350886381/5000000000) := sin_encl2 _ (3317/1024) (iadd (-1248059891/10000000000) (-350886381/5000000000) (imul_py (-975099701/10000000000) (-121841619/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-27296019/1000000000) (27296019/1000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2480464623/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-350886381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1451614927/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-270496411/1000000000) := imul_px (-1451614927/5000000000) (-270496411/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-181549871/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-11957627/625000000) := imul_px (-181549871/5000000000) (-11957627/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-76107327/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1094482407/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3514021931/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2415101859/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp106 rp107 h1 h2
  have hx9r : (3833607581305736759/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6145637142811899467/204800000000000000) := imul_nn (3833607581305736759/128000000000000000) (6145637142811899467/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5051121/1048576) (5112079/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9925/2048) (30479/1048576) (by norm_num) hx9
  have hc9r : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (101381731/625000000) := cos_encl2 _ (9925/2048) (isub (261349871/2500000000) (101381731/625000000) (imul_nn (133347181/1000000000) (133403537/1000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-144036163/5000000000) (144036163/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493382743/500000000) := sin_encl2 _ (9925/2048) (iadd (-2487348621/2500000000) (-493382743/500000000) (imul_py (-396424721/400000000) (-9906431319/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-38776459/10000000000) (38776459/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (101381731/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-493382743/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (33097143/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (55005791/1250000000) := imul_nn (33097143/1250000000) (55005791/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1349538787/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-624816043/2500000000) := imul_px (-1349538787/5000000000) (-624816043/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-9913041/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (306905747/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (814944357/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1165469773/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp108 rp109 h1 h2
  have hx10r : (1606974136399891469/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3220165252553420793/102400000000000000) := imul_nn (1606974136399891469/51200000000000000) (3220165252553420793/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6556947/1048576) (6620909/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12869/2048) (31981/1048576) (by norm_num) hx10
  have hc10r : (2498798319/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000076539/5000000000) := cos_encl2 _ (12869/2048) (isub (2498798319/2500000000) (5000076539/5000000000) (imul_nn (4997673817/5000000000) (7812499/7812500) pt24.1 hd10.1 (by norm_num)) (imul_px (-77179/5000000000) (77179/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-299935909/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (19378471/625000000) := sin_encl2 _ (12869/2048) (iadd (-299935909/10000000000) (19378471/625000000) (imul_nn (1264659/2500000000) (5060991/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-60998909/2000000000) (60998909/2000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2498798319/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5000076539/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-299935909/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (19378471/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2370232131/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2548337249/10000000000) := imul_nn (2370232131/10000000000) (2548337249/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-15286523/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (39505699/5000000000) := imul_px (-15286523/2000000000) (39505699/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2330579967/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (63794781/156250000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (369255871/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (75310967/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp110 rp111 h1 h2
  have hx11r : (8367455554426645943/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (6706913078019538611/204800000000000000) := imul_nn (8367455554426645943/256000000000000000) (6706913078019538611/204800000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1331107/1048576) (1397853/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2665/2048) (33373/1048576) (by norm_num) hx11
  have hc11r : (1177312797/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1484766351/5000000000) := cos_encl2 _ (2665/2048) (isub (1177312797/5000000000) (1484766351/5000000000) (imul_nn (1330702417/5000000000) (1331376731/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-7669481/250000000) (7669481/250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4774670379/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9723717453/10000000000) := sin_encl2 _ (2665/2048) (iadd (4774670379/5000000000) (9723717453/10000000000) (imul_nn (9634088141/10000000000) (963897007/1000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-84747383/10000000000) (84747383/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1177312797/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1484766351/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4774670379/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9723717453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (65759901/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (178772833/2500000000) := imul_nn (65759901/1250000000) (178772833/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (213354923/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2341562381/10000000000) := imul_nn (213354923/1000000000) (2341562381/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (114266367/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1199489329/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (718015243/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (190060533/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp112 rp113 h1 h2
  have hx12r : (17342163508863912677/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (6950283899459533721/204800000000000000) := imul_nn (17342163508863912677/512000000000000000) (6950283899459533721/204800000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (321845/131072) (330443/131072) hx12r (by norm_num)
  have hd12 := dtrig _ (637/256) (4299/131072) (by norm_num) hx12
  have hc12r : (-2035027857/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7737125823/10000000000) := cos_encl2 _ (637/256) (isub (-2035027857/2500000000) (-7737125823/10000000000) (imul_py (-7940754211/10000000000) (-49603019/62500000) pt30.1 hd12.1 (by norm_num)) (imul_px (-199357217/10000000000) (199357217/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1453619023/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (253545573/400000000) := sin_encl2 _ (637/256) (iadd (1453619023/2500000000) (253545573/400000000) (imul_nn (37968269/62500000) (6078192377/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-65111737/2500000000) (65111737/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2035027857/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-7737125823/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1453619023/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (253545573/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-93075811/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-818579863/5000000000) := imul_px (-93075811/500000000) (-818579863/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (1230331043/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (724773857/5000000000) := imul_nn (1230331043/10000000000) (724773857/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (199028591/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (316079759/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (820478403/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6201061039/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-1284074021/10000000000) (-23323663/625000000) hM hS12 (by norm_num)
  have e2 := imul_nn (55919128657/10000000000) (42344647769/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-279227433/125000000) (-2455739589/1250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (8074214999/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (32335100109/5000000000) := iadd (8074214999/2500000000) (32335100109/5000000000) (iadd (13658763659/2500000000) (8431611693/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (13564653677/10000000000) (8633545761/2000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-314897631/1250000000) (-307679401/2000000000) hM hI12 (by norm_num)
  have f3 := icmul (3690993129/2500000000) (2174321571/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-1145760943/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (30922937337/10000000000) := isub (-1145760943/5000000000) (30922937337/10000000000) (isub (7551525341/5000000000) (45686909853/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (613934897/10000000000) (151248193/2000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (16770469431/10000000000) (2474600193/1250000000) hT hi12 (by norm_num)
  have hY := iadd (2173050541/1250000000) (20553042509/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-25423148767/10000000000) (-22315893999/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-588878759/10000000000) (-461374141/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-12480887313/5000000000) (-543175381/250000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-373547487259/2000000000) (-186022983551/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1597366333/625000000) (34143066407/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (15227466839/500000000) (347682353237/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (1572231509/5000000000) (2474600193/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (153846899899/5000000000) (352631553623/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-794473399/1250000000) (-1046057531/2500000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-135368726557/5000000000) (-114434925687/5000000000) hw hi12 (by norm_num)
  have hZI := isub (111257032091/5000000000) (26655322299/1000000000) g3 g4 (by norm_num)
  have hPR2 : (24157101239/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (114114899/19531250) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1011722229/1000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (45254888699/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (24157101239/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1011722229/1000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (19/32) (5/8) (13985/1024) (3836687/16777216) (24157101239/10000000000) (1011722229/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (13985/1024) ≤ t) (h4 : t ≤ (3503/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13985/1024) ≤ t ∧ t ≤ (3503/256) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp92 rp93 h1 h2
  have hx2r : (969366332011781079/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1214047286752300751/128000000000000000) := imul_nn (969366332011781079/102400000000000000) (1214047286752300751/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (417229/131072) (419635/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3269/1024) (1203/131072) (by norm_num) hx2
  have hc2r : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9982024321/10000000000) := cos_encl2 _ (3269/1024) (isub (-9991764171/10000000000) (-9982024321/10000000000) (imul_py (-2496776143/2500000000) (-124833549/125000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-4659599/10000000000) (4659599/10000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-207999303/5000000000) := sin_encl2 _ (3269/1024) (iadd (-599346511/10000000000) (-207999303/5000000000) (imul_py (-507683251/10000000000) (-253830933/5000000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-4583163/500000000) (4583163/500000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9982024321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-207999303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6620727371/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6472540403/10000000000) := imul_px (-6620727371/10000000000) (-6472540403/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-198569031/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-269741657/10000000000) := imul_px (-198569031/5000000000) (-269741657/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3379272629/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3527459597/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-198569031/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-269741657/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp94 rp95 h1 h2
  have hx3r : (1536409285701048433/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3848438847207503497/256000000000000000) := imul_nn (1536409285701048433/102400000000000000) (3848438847207503497/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1278017/524288) (1293247/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2511/1024) (7615/524288) (by norm_num) hx3
  have hc3r : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-762279153/1000000000) := cos_encl2 _ (2511/1024) (isub (-1561677609/2000000000) (-762279153/1000000000) (imul_py (-771599673/1000000000) (-1543036569/2000000000) pt42.1 hd3.1 (by norm_num)) (imul_px (-18478263/2000000000) (18478263/2000000000) pt42.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (809144383/1250000000) := sin_encl2 _ (2511/1024) (iadd (3124171363/5000000000) (809144383/1250000000) (imul_nn (6360413411/10000000000) (6361084379/10000000000) pt42.2 hd3.1 (by norm_num)) (imul_nx (-22414137/2000000000) (22414137/2000000000) pt42.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-762279153/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (809144383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2033484109/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1918152401/5000000000) := imul_px (-2033484109/5000000000) (-1918152401/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1572294553/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3371517369/10000000000) := imul_nn (1572294553/5000000000) (3371517369/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-687695589/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-61769041/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (686862761/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (96930491/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp96 rp97 h1 h2
  have hx4r : (1938732664024862763/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (242809457350304617/12800000000000000) := imul_nn (1938732664024862763/102400000000000000) (242809457350304617/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (87229/1048576) (125763/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (13/128) (19267/1048576) (by norm_num) hx4
  have hc4r : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (996709909/1000000000) := cos_encl2 _ (13/128) (isub (9928160729/10000000000) (996709909/1000000000) (imul_nn (155418597/156250000) (9948469611/10000000000) pt45.1 hd4.1 (by norm_num)) (imul_px (-18629479/10000000000) (18629479/10000000000) pt45.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196677471/10000000000) := sin_encl2 _ (13/128) (iadd (415455569/5000000000) (1196677471/10000000000) (imul_nn (1013708727/10000000000) (506939941/5000000000) pt45.2 hd4.1 (by norm_num)) (imul_px (-182797589/10000000000) (182797589/10000000000) pt45.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (996709909/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1196677471/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (834855193/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (136755823/312500000) := imul_nn (834855193/2000000000) (136755823/312500000) hp4 hc4 (by norm_num)
  have hi4 : (349354979/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (52541703/1000000000) := imul_nn (349354979/10000000000) (52541703/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (435822547/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4067341131/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3096806023/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1813596371/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp98 rp99 h1 h2
  have hx5r : (4501597841075568099/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (563786100725976997/25600000000000000) := imul_nn (4501597841075568099/204800000000000000) (563786100725976997/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1641493/524288) (1663979/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (807/256) (11243/524288) (by norm_num) hx5
  have hc5r : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9994817457/10000000000) := cos_encl2 _ (807/256) (isub (-2500431883/2500000000) (-9994817457/10000000000) (imul_py (-2499855519/2500000000) (-9997122913/10000000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-144091/625000000) (144091/625000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53473321/5000000000) := sin_encl2 _ (807/256) (iadd (-321939707/10000000000) (53473321/5000000000) (imul_py (-107508893/10000000000) (-26871043/2500000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-107215407/5000000000) (107215407/5000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9994817457/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (53473321/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-480808067/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3655261487/10000000000) := imul_px (-480808067/1250000000) (-3655261487/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-61905789/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (20564771/5000000000) := imul_px (-61905789/5000000000) (20564771/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-562319/15625000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (103019911/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (594598889/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (917080571/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp100 rp101 h1 h2
  have hx6r : (5011551235428257437/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1255306684141798867/51200000000000000) := imul_nn (5011551235428257437/204800000000000000) (1255306684141798867/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2946973/524288) (2971747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1445/256) (12387/524288) (by norm_num) hx6
  have hc6r : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8169828381/10000000000) := cos_encl2 _ (1445/256) (isub (1577181431/2000000000) (8169828381/10000000000) (imul_nn (1605349463/2000000000) (8028988221/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-880251/62500000) (880251/62500000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5769793983/10000000000) := sin_encl2 _ (1445/256) (iadd (-1537712191/2500000000) (-5769793983/10000000000) (imul_py (-2980576629/5000000000) (-5959489489/10000000000) pt51.2 hd6.1 (by norm_num)) (imul_px (-94847753/5000000000) (94847753/5000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8169828381/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5769793983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2573397789/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2819589293/10000000000) := imul_nn (2573397789/10000000000) (2819589293/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2122794569/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1882849339/10000000000) := imul_px (-2122794569/10000000000) (-1882849339/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2213513629/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3231668937/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (212549969/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (357094589/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp102 rp103 h1 h2
  have hx7r : (5442710686905098063/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1704130813035970653/64000000000000000) := imul_nn (5442710686905098063/204800000000000000) (1704130813035970653/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (756543/524288) (783553/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (47/32) (13505/524288) (by norm_num) hx7
  have hc7r : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1274940509/10000000000) := cos_encl2 _ (47/32) (isub (76210773/1000000000) (1274940509/10000000000) (imul_nn (50917757/500000000) (1018693099/10000000000) pt54.1 hd7.1 (by norm_num)) (imul_px (-25624741/1000000000) (25624741/1000000000) pt54.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9974218159/10000000000) := sin_encl2 _ (47/32) (iadd (4959218671/5000000000) (9974218159/10000000000) (imul_nn (9944677597/10000000000) (621748619/625000000) pt54.2 hd7.1 (by norm_num)) (imul_px (-5248051/2000000000) (5248051/2000000000) pt54.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1274940509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9974218159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (225855079/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (200762777/5000000000) := imul_nn (225855079/10000000000) (200762777/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (587877373/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3141247327/10000000000) := imul_nn (587877373/2000000000) (3141247327/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (609842177/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3633194491/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3789586741/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (307920017/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp104 rp105 h1 h2
  have hx8r : (5816197992075886097/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7284283720507586681/256000000000000000) := imul_nn (5816197992075886097/204800000000000000) (7284283720507586681/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3425061/1048576) (3482843/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3373/1024) (28891/1048576) (by norm_num) hx8
  have hc8r : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7686407/7812500) := cos_encl2 _ (3373/1024) (isub (-9925982573/10000000000) (-7686407/7812500) (imul_py (-9884167649/10000000000) (-2470103971/2500000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-10453731/2500000000) (10453731/2500000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-622364479/5000000000) := sin_encl2 _ (3373/1024) (iadd (-1789974143/10000000000) (-622364479/5000000000) (imul_py (-1517639579/10000000000) (-758531761/5000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-68083641/2500000000) (68083641/2500000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7686407/7812500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-622364479/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2887779451/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2682265879/10000000000) := imul_px (-2887779451/10000000000) (-2682265879/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-16273737/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-339346419/10000000000) := imul_px (-16273737/312500000) (-339346419/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-448410743/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (237732153/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3268827157/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4587373853/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp106 rp107 h1 h2
  have hx9r : (1536409285701697337/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7696877694411899833/256000000000000000) := imul_nn (1536409285701697337/51200000000000000) (7696877694411899833/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5112069/1048576) (5172987/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2511/512) (30459/1048576) (by norm_num) hx9
  have hc9r : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2192468179/10000000000) := cos_encl2 _ (2511/512) (isub (202671169/1250000000) (2192468179/10000000000) (imul_nn (1906516423/10000000000) (476830277/2500000000) pt60.1 hd9.1 (by norm_num)) (imul_nx (-285147071/10000000000) (285147071/10000000000) pt60.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-487843799/500000000) := sin_encl2 _ (2511/512) (iadd (-9871825051/10000000000) (-487843799/500000000) (imul_py (-2454105313/2500000000) (-9812279779/10000000000) pt60.2 hd9.1 (by norm_num)) (imul_px (-55403799/10000000000) (55403799/10000000000) pt60.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2192468179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-487843799/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (41065789/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (297387027/5000000000) := imul_nn (41065789/1000000000) (297387027/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-669508623/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2471206271/10000000000) := imul_px (-669508623/2500000000) (-2471206271/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-37752853/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (772851333/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (118158533/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1058083791/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp108 rp109 h1 h2
  have hx10r : (644033050510172867/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4032977790380633907/128000000000000000) := imul_nn (644033050510172867/20480000000000000) (4032977790380633907/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (32501/1048576) (96523/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (63/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999925187/5000000000) := cos_encl2 _ (63/1024) (isub (311176851/312500000) (4999925187/5000000000) (imul_nn (9976429303/10000000000) (9981080303/10000000000) pt63.1 hd10.1 (by norm_num)) (imul_px (-18770071/10000000000) (18770071/10000000000) pt63.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (919549429/10000000000) := sin_encl2 _ (63/1024) (iadd (38732089/1250000000) (919549429/10000000000) (imul_nn (76819977/1250000000) (24593853/400000000) pt63.2 hd10.1 (by norm_num)) (imul_px (-2380493/78125000) (2380493/78125000) pt63.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4999925187/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (919549429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2361331413/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2548260111/10000000000) := imul_nn (2361331413/10000000000) (2548260111/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (9184819/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (11716431/500000000) := imul_nn (9184819/1250000000) (11716431/500000000) hp10 hs10 (by norm_num)
  have hS10 : (7261183/31250000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4093962777/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (664271217/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1175248101/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp110 rp111 h1 h2
  have hx11r : (3353456539007211449/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8399827140615818289/256000000000000000) := imul_nn (3353456539007211449/102400000000000000) (8399827140615818289/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1397343/1048576) (1463713/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1397/1024) (33185/1048576) (by norm_num) hx11
  have hc11r : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2360482803/10000000000) := cos_encl2 _ (1397/1024) (isub (173995457/1000000000) (2360482803/10000000000) (imul_nn (409941039/2000000000) (1025366089/5000000000) pt66.1 hd11.1 (by norm_num)) (imul_px (-495601/16000000) (495601/16000000) pt66.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9852367271/10000000000) := sin_encl2 _ (1397/1024) (iadd (9717663983/10000000000) (9852367271/10000000000) (imul_nn (1222820613/1250000000) (195749327/200000000) pt66.2 hd11.1 (by norm_num)) (imul_px (-64900921/10000000000) (64900921/10000000000) pt66.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2360482803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9852367271/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (388747121/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (568426403/10000000000) := imul_nn (388747121/10000000000) (568426403/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2171156631/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2316936/9765625) := imul_nn (2171156631/10000000000) (2316936/9765625) hp11 hs11 (by norm_num)
  have hS11 : (2712325681/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (233119459/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (354428481/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2361519333/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp112 rp113 h1 h2
  have hx12r : (6950283899454415211/204800000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8704627994210492179/256000000000000000) := imul_nn (6950283899454415211/204800000000000000) (8704627994210492179/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2643343/1048576) (2712177/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2615/1024) (34417/1048576) (by norm_num) hx12
  have hc12r : (-8503207507/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1626931417/2000000000) := cos_encl2 _ (2615/1024) (isub (-8503207507/10000000000) (-1626931417/2000000000) (imul_py (-4160586723/5000000000) (-4158345573/5000000000) pt69.1 hd12.1 (by norm_num)) (imul_px (-182034061/10000000000) (182034061/10000000000) pt69.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (5269886037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5819118701/10000000000) := sin_encl2 _ (2615/1024) (iadd (5269886037/10000000000) (5819118701/10000000000) (imul_nn (277150433/500000000) (2772998039/5000000000) pt69.2 hd12.1 (by norm_num)) (imul_nx (-273122623/10000000000) (273122623/10000000000) pt69.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8503207507/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1626931417/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (5269886037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5819118701/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-243068827/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-860638257/5000000000) := imul_px (-243068827/1250000000) (-860638257/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (1115096921/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (133074147/1000000000) := imul_nn (1115096921/10000000000) (133074147/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (153555013/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1470556333/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3950524769/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (756722517/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp115 rp116 h1 h2
  have hx13r : (7174163352817295403/204800000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (898501759919089229/25600000000000000) := imul_nn (7174163352817295403/204800000000000000) (898501759919089229/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3789651/1048576) (3860653/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7471/2048) (35501/1048576) (by norm_num) hx13
  have hc13r : (-8909375077/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8575959883/10000000000) := cos_encl2 _ (7471/2048) (isub (-8909375077/10000000000) (-8575959883/10000000000) (imul_py (-8745173531/10000000000) (-8740161429/10000000000) pt114.1 hd13.1 (by norm_num)) (imul_nx (-82100773/5000000000) (82100773/5000000000) pt114.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-5146022283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-22755413/50000000) := sin_encl2 _ (7471/2048) (iadd (-5146022283/10000000000) (-22755413/50000000) (imul_py (-242497113/500000000) (-4847162623/10000000000) pt114.2 hd13.1 (by norm_num)) (imul_nx (-296080023/10000000000) (296080023/10000000000) pt114.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8909375077/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8575959883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-5146022283/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-22755413/50000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1942869817/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-345221467/2000000000) := imul_px (-1942869817/10000000000) (-345221467/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-561097231/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-57250567/625000000) := imul_px (-561097231/5000000000) (-57250567/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-36721711/312500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1215005331/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2828330307/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (642221383/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp118 rp119 h1 h2
  have hx14r : (92268041886640663/2560000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1155577228205672557/32000000000000000) := imul_nn (92268041886640663/2560000000000000) (1155577228205672557/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4850999/1048576) (4924105/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (4773/1024) (36553/1048576) (by norm_num) hx14
  have hc14r : (-430238017/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-163887221/10000000000) := cos_encl2 _ (4773/1024) (isub (-430238017/5000000000) (-163887221/10000000000) (imul_py (-128084319/2500000000) (-512025979/10000000000) pt117.1 hd14.1 (by norm_num)) (imul_nx (-174069379/5000000000) (174069379/5000000000) pt117.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2501181701/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9962939/10000000) := sin_encl2 _ (4773/1024) (iadd (-2501181701/2500000000) (-9962939/10000000) (imul_py (-4993433451/5000000000) (-4990399451/5000000000) pt117.2 hd14.1 (by norm_num)) (imul_nx (-8929951/5000000000) (8929951/5000000000) pt117.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-430238017/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (-163887221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2501181701/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9962939/10000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-179566579/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (-3936631/1250000000) := imul_px (-179566579/10000000000) (-3936631/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1043907377/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1914507559/10000000000) := imul_px (-1043907377/5000000000) (-1914507559/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1354661331/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1183512283/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (740515553/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (644652701/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-96160373/2000000000) (275165583/5000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (252834717/250000000) (43072098/9765625) hT hI14 (by norm_num)
  have e3 := icmul (-1256966053/5000000000) (-27556417/625000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (7118654709/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (22107628423/5000000000) := iadd (7118654709/10000000000) (22107628423/5000000000) (iadd (1926517363/2000000000) (22328079759/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-18536635323/10000000000) (16194701279/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-1309450799/10000000000) (-69423333/2500000000) hM hI14 (by norm_num)
  have f3 := icmul (-7307351639/2500000000) (-13401552913/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (1708832767/2000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (23366779317/5000000000) := isub (1708832767/2000000000) (23366779317/5000000000) (isub (-18258941991/10000000000) (8752076039/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (11809893/10000000000) (72948923/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-28568808919/10000000000) (-204272371/78125000) hT hi14 (by norm_num)
  have hY := iadd (-14278499513/5000000000) (-5214782913/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2457116119/10000000000) (-430107691/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (358970167/5000000000) (106021843/1250000000) hM hi14 (by norm_num)
  have hYI := isub (-3305290863/10000000000) (-45921921/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-57/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1874946441651/10000000000) (-933712468147/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6401824951/2500000000) (3503/1024) hT h2s (by norm_num)
  have g1 := imul_nx (1176218063/2000000000) (16833885917/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-714220223/1000000000) (-612817113/1250000000) hwi hi14 (by norm_num)
  have hZ := iadd (-252222383/2000000000) (2876523493/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-61427903/1000000000) (-10080649/1250000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (357519915639/10000000000) (12232940137/312500000) hw hi14 (by norm_num)
  have hZI := isub (-196034181707/5000000000) (-357600560831/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5037026343/2500000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (14666244499/2500000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1696111897/2500000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (462576293/100000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5037026343/2500000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1696111897/2500000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (19/32) (5/8) (3503/256) (3501117/16777216) (5037026343/2500000000) (1696111897/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (28051/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (28051/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp121 rp122 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9721735780955977267/1024000000000000000) := imul_nn (1214047286749113021/128000000000000000) (9721735780955977267/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1678461/524288) (1683331/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3283/1024) (2435/524288) (by norm_num) hx2
  have hc2r : (-9982222223/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4988065499/5000000000) := cos_encl2 _ (3283/1024) (isub (-9982222223/10000000000) (-4988065499/5000000000) (imul_py (-399169217/400000000) (-2494780699/2500000000) pt120.1 hd2.1 (by norm_num)) (imul_nx (-1495899/5000000000) (1495899/5000000000) pt120.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-690521473/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-37363723/625000000) := sin_encl2 _ (3283/1024) (iadd (-690521473/10000000000) (-37363723/625000000) (imul_py (-128834799/2000000000) (-322083523/5000000000) pt120.2 hd2.1 (by norm_num)) (imul_nx (-23173739/5000000000) (23173739/5000000000) pt120.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9982222223/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4988065499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-690521473/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-37363723/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-705849869/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1395640201/2000000000) := imul_px (-705849869/1000000000) (-1395640201/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-122068133/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-418168637/10000000000) := imul_px (-122068133/2500000000) (-418168637/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (294150131/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (604359799/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-122068133/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-418168637/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp124 rp125 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30817173309454090949/2048000000000000000) := imul_nn (1924219423600562267/128000000000000000) (30817173309454090949/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2585983/1048576) (2601601/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2533/1024) (7809/1048576) (by norm_num) hx3
  have hc3r : (-7896996587/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7804524579/10000000000) := cos_encl2 _ (2533/1024) (isub (-7896996587/10000000000) (-7804524579/10000000000) (imul_py (-7850869439/10000000000) (-7850651727/10000000000) pt123.1 hd3.1 (by norm_num)) (imul_px (-11531787/2500000000) (11531787/2500000000) pt123.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3067608329/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3126161541/5000000000) := sin_encl2 _ (2533/1024) (iadd (3067608329/5000000000) (3126161541/5000000000) (imul_nn (6193683989/10000000000) (6193855751/10000000000) pt123.2 hd3.1 (by norm_num)) (imul_nx (-58467331/10000000000) (58467331/10000000000) pt123.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7896996587/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7804524579/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3067608329/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3126161541/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1139833609/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4429255131/10000000000) := imul_px (-1139833609/2500000000) (-4429255131/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (870470699/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (902445367/2500000000) := imul_nn (870470699/2500000000) (902445367/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-808916563/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-175932017/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (374201283/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3191612831/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp127 rp128 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1944347156189949989/102400000000000000) := imul_nn (2428094573499854937/128000000000000000) (1944347156189949989/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (3919/32768) (4529/32768) hx4r (by norm_num)
  have hd4 := dtrig _ (33/256) (305/32768) (by norm_num) hx4
  have hc4r : (9904636077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4964498047/5000000000) := cos_encl2 _ (33/256) (isub (9904636077/10000000000) (4964498047/5000000000) (imul_nn (9916601291/10000000000) (61981443/62500000) pt126.1 hd4.1 (by norm_num)) (imul_px (-5982607/5000000000) (5982607/5000000000) pt126.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1193133409/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (688900897/5000000000) := sin_encl2 _ (33/256) (iadd (1193133409/10000000000) (688900897/5000000000) (imul_nn (642719879/5000000000) (257099089/2000000000) pt126.2 hd4.1 (by norm_num)) (imul_px (-92306349/10000000000) (92306349/10000000000) pt126.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9904636077/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4964498047/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1193133409/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (688900897/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4846198641/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4964499231/10000000000) := imul_nn (4846198641/10000000000) (4964499231/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (583783337/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (344450531/5000000000) := imul_nn (583783337/10000000000) (344450531/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (645673103/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (711408619/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3577393601/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3880513893/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp130 rp131 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4514634288171390449/204800000000000000) := imul_nn (5637861007253384001/256000000000000000) (4514634288171390449/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (831871/262144) (837505/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (6521/2048) (2817/262144) (by norm_num) hx5
  have hc5r : (-4997769579/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9985833223/10000000000) := cos_encl2 _ (6521/2048) (isub (-4997769579/5000000000) (-9985833223/10000000000) (imul_py (-4995487311/5000000000) (-9990397759/10000000000) pt129.1 hd5.1 (by norm_num)) (imul_nx (-570567/1250000000) (570567/1250000000) pt129.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-266064489/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317378379/10000000000) := sin_encl2 _ (6521/2048) (iadd (-266064489/5000000000) (-317378379/10000000000) (imul_py (-212382971/5000000000) (-84948283/2000000000) pt129.2 hd5.1 (by norm_num)) (imul_nx (-26840759/2500000000) (26840759/2500000000) pt129.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4997769579/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9985833223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-266064489/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-317378379/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-223507137/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2177447867/5000000000) := imul_px (-223507137/500000000) (-2177447867/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-118987703/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-69205529/5000000000) := imul_px (-118987703/5000000000) (-69205529/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-49671089/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-797852639/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (667883639/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (748420567/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp133 rp134 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10052128974268227239/409600000000000000) := imul_nn (6276533420702604863/256000000000000000) (10052128974268227239/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2971743/524288) (2984353/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11633/2048) (6305/524288) (by norm_num) hx6
  have hc6r : (2041882201/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8304527097/10000000000) := cos_encl2 _ (11633/2048) (isub (2041882201/2500000000) (8304527097/10000000000) (imul_nn (2058932541/2500000000) (8236325737/10000000000) pt132.1 hd6.1 (by norm_num)) (imul_nx (-852517/125000000) (852517/125000000) pt132.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1154057299/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2785889523/5000000000) := sin_encl2 _ (11633/2048) (iadd (-1154057299/2000000000) (-2785889523/5000000000) (imul_py (-708904727/1250000000) (-226833109/400000000) pt132.2 hd6.1 (by norm_num)) (imul_px (-99048679/10000000000) (99048679/10000000000) pt132.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2041882201/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8304527097/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1154057299/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2785889523/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3242323089/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (423788763/1250000000) := imul_nn (3242323089/10000000000) (423788763/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-2355710371/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2211869499/10000000000) := imul_px (-2355710371/10000000000) (-2211869499/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (250068233/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (518491493/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (61481739/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (191279167/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp136 rp137 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13646181397793894601/512000000000000000) := imul_nn (6816523252137489637/256000000000000000) (13646181397793894601/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1566887/1048576) (1594201/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3087/2048) (13657/1048576) (by norm_num) hx7
  have hc7r : (126065037/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (47767251/625000000) := cos_encl2 _ (3087/2048) (isub (126065037/2500000000) (47767251/625000000) (imul_nn (317120591/5000000000) (317147491/5000000000) pt135.1 hd7.1 (by norm_num)) (imul_px (-64990517/5000000000) (64990517/5000000000) pt135.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9970755493/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1248515561/1250000000) := sin_encl2 _ (3087/2048) (iadd (9970755493/10000000000) (1248515561/1250000000) (imul_nn (9979016761/10000000000) (498993161/500000000) pt135.2 hd7.1 (by norm_num)) (imul_px (-2065317/2500000000) (2065317/2500000000) pt135.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (126065037/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (47767251/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9970755493/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1248515561/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (184884631/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (288869291/10000000000) := imul_nn (184884631/10000000000) (288869291/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3655730999/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (755031527/2000000000) := imul_nn (3655730999/10000000000) (755031527/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (437086099/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (720331689/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4639438823/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5305390971/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp139 rp140 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58330414685686073077/2048000000000000000) := imul_nn (7284283720501190203/256000000000000000) (58330414685686073077/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482331/1048576) (3511589/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3415/1024) (14629/1048576) (by norm_num) hx8
  have hc8r : (-9840434941/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9785860709/10000000000) := cos_encl2 _ (3415/1024) (isub (-9840434941/10000000000) (-9785860709/10000000000) (imul_py (-4906812677/5000000000) (-1226583787/1250000000) pt138.1 hd8.1 (by norm_num)) (imul_nx (-26809587/10000000000) (26809587/10000000000) pt138.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-64330241/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-892277501/5000000000) := sin_encl2 _ (3415/1024) (iadd (-64330241/312500000) (-892277501/5000000000) (imul_py (-384330973/2000000000) (-1921467849/10000000000) pt138.2 hd8.1 (by norm_num)) (imul_nx (-136912847/10000000000) (136912847/10000000000) pt138.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9840434941/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9785860709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-64330241/312500000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-892277501/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1739560273/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3349215391/10000000000) := imul_px (-1739560273/5000000000) (-3349215391/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-727813889/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-610764781/10000000000) := imul_px (-727813889/10000000000) (-610764781/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1293690051/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-93577727/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1955812467/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (469462619/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp142 rp143 h1 h2
  have hx9r : (1924219423601374963/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61634346618883300661/2048000000000000000) := imul_nn (1924219423601374963/64000000000000000) (61634346618883300661/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2586409/524288) (2601687/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10133/2048) (7639/524288) (by norm_num) hx9
  have hc9r : (2190045879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (77301997/312500000) := cos_encl2 _ (10133/2048) (isub (2190045879/10000000000) (77301997/312500000) (imul_nn (1165865563/5000000000) (2331978657/10000000000) pt141.1 hd9.1 (by norm_num)) (imul_nx (-141685247/10000000000) (141685247/10000000000) pt141.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4879135271/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9689283387/10000000000) := sin_encl2 _ (10133/2048) (iadd (-4879135271/5000000000) (-9689283387/10000000000) (imul_py (-4862146531/5000000000) (-9723260867/10000000000) pt141.2 hd9.1 (by norm_num)) (imul_px (-849437/250000000) (849437/250000000) pt141.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2190045879/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (77301997/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4879135271/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9689283387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (705377713/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (206138757/2500000000) := imul_nn (705377713/10000000000) (206138757/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-3252758399/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3120758623/10000000000) := imul_px (-3252758399/10000000000) (-3120758623/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-294156169/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (356666393/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (131773307/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1573867567/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp145 rp146 h1 h2
  have hx10r : (806595558075486433/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32294907221800502919/1024000000000000000) := imul_nn (806595558075486433/25600000000000000) (32294907221800502919/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (96163/1048576) (128093/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (219/2048) (15965/1048576) (by norm_num) hx10
  have hc10r : (4962738989/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9959130561/10000000000) := cos_encl2 _ (219/2048) (isub (4962738989/5000000000) (9959130561/10000000000) (imul_nn (4970864023/5000000000) (9942880493/10000000000) pt144.1 hd10.1 (by norm_num)) (imul_px (-4062517/2500000000) (4062517/2500000000) pt144.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (915791019/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1218683601/10000000000) := sin_encl2 _ (219/2048) (iadd (915791019/10000000000) (1218683601/10000000000) (imul_nn (33349233/312500000) (266824791/2500000000) pt144.2 hd10.1 (by norm_num)) (imul_px (-151384437/10000000000) (151384437/10000000000) pt144.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4962738989/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9959130561/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (915791019/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1218683601/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (3027793241/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (49208673/156250000) := imul_nn (3027793241/10000000000) (49208673/156250000) hp10 hc10 (by norm_num)
  have hi10 : (139682233/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (96345443/2500000000) := imul_nn (139682233/5000000000) (96345443/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2439480903/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (701204293/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (938231001/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1959249339/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp148 rp149 h1 h2
  have hx11r : (4199913570304705651/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67263360297292126413/2048000000000000000) := imul_nn (4199913570304705651/128000000000000000) (67263360297292126413/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1463523/1048576) (1496861/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2891/2048) (16669/1048576) (by norm_num) hx11
  have hc11r : (178485071/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (435499389/2500000000) := cos_encl2 _ (2891/2048) (isub (178485071/1250000000) (435499389/2500000000) (imul_nn (1584838923/10000000000) (1585039201/10000000000) pt147.1 hd11.1 (by norm_num)) (imul_px (-31391671/2000000000) (31391671/2000000000) pt147.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (615446179/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9898780527/10000000000) := sin_encl2 _ (2891/2048) (iadd (615446179/625000000) (9898780527/10000000000) (imul_nn (9872335911/10000000000) (246839587/250000000) pt147.2 hd11.1 (by norm_num)) (imul_px (-25197047/10000000000) (25197047/10000000000) pt147.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (178485071/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (435499389/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (615446179/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9898780527/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (103672501/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (262616119/5000000000) := imul_nn (103672501/2500000000) (262616119/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2859840069/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1492297917/5000000000) := imul_nn (2859840069/10000000000) (1492297917/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2854170907/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4031253703/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (379807107/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4943845173/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp151 rp152 h1 h2
  have hx12r : (8704627994204081689/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (69704116433228237543/2048000000000000000) := imul_nn (8704627994204081689/256000000000000000) (69704116433228237543/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1356083/524288) (1373389/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5331/2048) (8653/524288) (by norm_num) hx12
  have hc12r : (-8669105547/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8498633771/10000000000) := cos_encl2 _ (5331/2048) (isub (-8669105547/10000000000) (-8498633771/10000000000) (imul_py (-8584454243/10000000000) (-343331403/400000000) pt150.1 hd12.1 (by norm_num)) (imul_px (-10581413/1250000000) (10581413/1250000000) pt150.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4986670309/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5270729471/10000000000) := sin_encl2 _ (5331/2048) (iadd (4986670309/10000000000) (5270729471/10000000000) (imul_nn (1282087653/2500000000) (320565573/625000000) pt150.2 hd12.1 (by norm_num)) (imul_nx (-141680303/10000000000) (141680303/10000000000) pt150.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8669105547/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8498633771/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4986670309/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (5270729471/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-625639179/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2359913117/10000000000) := imul_px (-625639179/2500000000) (-2359913117/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1384705941/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (304305891/2000000000) := imul_nn (1384705941/10000000000) (304305891/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (351614191/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (835670293/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (5182777011/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1616343657/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp154 rp155 h1 h2
  have hx13r : (8985017599184478297/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7194939442617862393/204800000000000000) := imul_nn (8985017599184478297/256000000000000000) (7194939442617862393/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3860641/1048576) (3896159/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7575/2048) (17759/1048576) (by norm_num) hx13
  have hc13r : (-536079509/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8396950387/10000000000) := cos_encl2 _ (7575/2048) (isub (-536079509/625000000) (-8396950387/10000000000) (imul_py (-8487719917/10000000000) (-4243251307/5000000000) pt153.1 hd13.1 (by norm_num)) (imul_nx (-89552227/10000000000) (89552227/10000000000) pt153.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-2715670419/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1028616263/2000000000) := sin_encl2 _ (7575/2048) (iadd (-2715670419/5000000000) (-1028616263/2000000000) (imul_py (-660948781/1250000000) (-1057366381/2000000000) pt153.2 hd13.1 (by norm_num)) (imul_nx (-14375059/1000000000) (14375059/1000000000) pt153.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-536079509/625000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8396950387/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-2715670419/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1028616263/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2378908547/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-559350841/2500000000) := imul_px (-2378908547/10000000000) (-559350841/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1506383723/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-54815841/400000000) := imul_px (-1506383723/10000000000) (-54815841/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-506823589/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-283031389/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (459549161/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (5094978603/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (137093329/5000000000) (506823589/5000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (25153136109/5000000000) (69784787497/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-30925811111/10000000000) (-7271560933/2500000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3930929553/2000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (41712190943/10000000000) := iadd (3930929553/2000000000) (41712190943/10000000000) (iadd (12645114719/2500000000) (2831937387/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5553479881/2000000000) (-7745773091/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-1273744651/5000000000) (-890376499/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (-19582988399/10000000000) (-712605933/400000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-4085749041/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (1438470461/1000000000) := isub (-4085749041/5000000000) (1438470461/1000000000) (isub (-25986646407/10000000000) (-5198283789/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (541871127/5000000000) (594727137/5000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-20632602449/10000000000) (-9375971241/5000000000) hT hi13 (by norm_num)
  have hY := iadd (-3909772039/2000000000) (-1097655513/625000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3258338069/1000000000) (-30615718687/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (331892787/5000000000) (376595931/5000000000) hM hi13 (by norm_num)
  have hYI := isub (-4167071569/1250000000) (-31279504261/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1878595221043/10000000000) (-37496585083/200000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (107006073/250000000) hT h2s (by norm_num)
  have g1 := imul_nx (26217183001/625000000) (44690062277/1000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-644768827/10000000000) (0) hwi hi13 (by norm_num)
  have hZ := iadd (418830159189/10000000000) (44690062277/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1018230647/10000000000) (0) hwi hr13 (by norm_num)
  have g4 := imul_nx (250904156/9765625) (282988526309/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-71001689239/2500000000) (-250904156/9765625) g3 g4 (by norm_num)
  have hPR2 : (31120700581/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (54351368623/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5647697913/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (29406030273/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (31120700581/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5647697913/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (1/2) (33/64) (28051/2048) (4653165/16777216) (31120700581/10000000000) (5647697913/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28051/2048) ≤ t) (h4 : t ≤ (14039/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28051/2048) ≤ t ∧ t ≤ (14039/1024) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp121 rp122 h1 h2
  have hx2r : (9721735780930450857/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4865546633946774263/512000000000000000) := imul_nn (9721735780930450857/1024000000000000000) (4865546633946774263/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3366659/1048576) (3376381/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6585/2048) (4861/1048576) (by norm_num) hx2
  have hc2r : (-9976240159/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4984651177/5000000000) := cos_encl2 _ (6585/2048) (isub (-9976240159/10000000000) (-4984651177/5000000000) (imul_py (-4986412419/5000000000) (-398908707/400000000) pt156.1 hd2.1 (by norm_num)) (imul_nx (-3415321/10000000000) (3415321/10000000000) pt156.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-391478913/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-43155353/625000000) := sin_encl2 _ (6585/2048) (iadd (-391478913/5000000000) (-43155353/625000000) (imul_py (-11511339/156250000) (-368358889/5000000000) pt156.2 hd2.1 (by norm_num)) (imul_nx (-4623213/1000000000) (4623213/1000000000) pt156.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9976240159/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4984651177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-391478913/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-43155353/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-7054268731/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6973424439/10000000000) := imul_px (-7054268731/10000000000) (-6973424439/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-553634919/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-482987607/10000000000) := imul_px (-553634919/10000000000) (-482987607/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (2945731269/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3026575561/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-553634919/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-482987607/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp124 rp125 h1 h2
  have hx3r : (15408586654701505039/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15423417920624076961/1024000000000000000) := imul_nn (15408586654701505039/1024000000000000000) (15423417920624076961/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2601515/1048576) (2616789/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (637/256) (7637/1048576) (by norm_num) hx3
  have hc3r : (-998127871/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7896274843/10000000000) := cos_encl2 _ (637/256) (isub (-998127871/1250000000) (-7896274843/10000000000) (imul_py (-7940754211/10000000000) (-19851359/25000000) pt30.1 hd3.1 (by norm_num)) (imul_px (-44268757/10000000000) (44268757/10000000000) pt30.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6020196979/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1534006641/2500000000) := sin_encl2 _ (637/256) (iadd (6020196979/10000000000) (1534006641/2500000000) (imul_nn (3039015583/5000000000) (6078192377/10000000000) pt30.2 hd3.1 (by norm_num)) (imul_nx (-57834187/10000000000) (57834187/10000000000) pt30.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-998127871/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7896274843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6020196979/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1534006641/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2305078253/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4481325609/10000000000) := imul_px (-2305078253/5000000000) (-4481325609/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1708303183/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3542637623/10000000000) := imul_nn (1708303183/5000000000) (3542637623/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1664425237/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-45460939/312500000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2862971447/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (95614063/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp127 rp128 h1 h2
  have hx4r : (19443471561873945429/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (973109326788731521/51200000000000000) := imul_nn (19443471561873945429/1024000000000000000) (973109326788731521/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (18115/131072) (20541/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (151/1024) (1213/131072) (by norm_num) hx4
  have hc4r : (2469363087/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1981014107/2000000000) := cos_encl2 _ (151/1024) (isub (2469363087/2500000000) (1981014107/2000000000) (imul_nn (2472762413/2500000000) (9891473231/10000000000) pt157.1 hd4.1 (by norm_num)) (imul_px (-1699663/1250000000) (1699663/1250000000) pt157.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1377667901/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (78040561/500000000) := sin_encl2 _ (151/1024) (iadd (1377667901/10000000000) (78040561/500000000) (imul_nn (1469208101/10000000000) (73463551/500000000) pt157.2 hd4.1 (by norm_num)) (imul_px (-457701/50000000) (457701/50000000) pt157.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2469363087/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1981014107/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1377667901/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (78040561/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2416449013/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4952536449/10000000000) := imul_nn (2416449013/5000000000) (4952536449/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (674073459/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (780405797/10000000000) := imul_nn (674073459/10000000000) (780405797/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3168472789/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3497786401/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1768522453/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3840055813/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp130 rp131 h1 h2
  have hx5r : (45146342881662767517/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2259489885267482461/102400000000000000) := imul_nn (45146342881662767517/2048000000000000000) (2259489885267482461/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3349547/1048576) (3371989/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1641/512) (11221/1048576) (by norm_num) hx5
  have hc5r : (-79893151/80000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9972494187/10000000000) := cos_encl2 _ (1641/512) (isub (-79893151/80000000) (-9972494187/10000000000) (imul_py (-9979854743/10000000000) (-9979283319/10000000000) pt158.1 hd5.1 (by norm_num)) (imul_nx (-1697283/2500000000) (1697283/2500000000) pt158.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-148244913/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-263797901/5000000000) := sin_encl2 _ (1641/512) (iadd (-148244913/2000000000) (-263797901/5000000000) (imul_py (-634428347/10000000000) (-31719601/500000000) pt158.2 hd5.1 (by norm_num)) (imul_nx (-53398109/5000000000) (53398109/5000000000) pt158.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-79893151/80000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9972494187/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-148244913/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-263797901/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4466164647/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2174539241/5000000000) := imul_px (-4466164647/10000000000) (-2174539241/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-41435729/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-230088431/10000000000) := imul_px (-41435729/1250000000) (-230088431/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-648845929/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-851292081/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1602779537/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1804983691/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp133 rp134 h1 h2
  have hx6r : (50260644871289971171/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5030902237701031771/204800000000000000) := imul_nn (50260644871289971171/2048000000000000000) (5030902237701031771/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (46627/8192) (46821/8192) hx6r (by norm_num)
  have hd6 := dtrig _ (11681/2048) (97/8192) (by norm_num) hx6
  have hc6r : (8301536451/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (843181927/1000000000) := cos_encl2 _ (11681/2048) (isub (8301536451/10000000000) (843181927/1000000000) (imul_nn (8366384587/10000000000) (4183485567/5000000000) pt159.1 hd6.1 (by norm_num)) (imul_nx (-8106017/1250000000) (8106017/1250000000) pt159.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-223029233/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1344300823/2500000000) := sin_encl2 _ (11681/2048) (iadd (-223029233/400000000) (-1344300823/2500000000) (imul_py (-5476659023/10000000000) (-2738137547/5000000000) pt159.2 hd6.1 (by norm_num)) (imul_px (-49535901/5000000000) (49535901/5000000000) pt159.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8301536451/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (843181927/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-223029233/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1344300823/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (823880269/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3442276933/10000000000) := imul_nn (823880269/2500000000) (3442276933/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-91051333/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2134627353/10000000000) := imul_px (-91051333/400000000) (-2134627353/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (998914609/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (647746213/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (929275749/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1475340029/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp136 rp137 h1 h2
  have hx7r : (54584725591124385329/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6829658145650011989/256000000000000000) := imul_nn (54584725591124385329/2048000000000000000) (6829658145650011989/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (199205/131072) (202587/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3139/2048) (1691/131072) (by norm_num) hx7
  have hc7r : (251771583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (509642321/10000000000) := cos_encl2 _ (3139/2048) (isub (251771583/10000000000) (509642321/10000000000) (imul_nn (380691109/10000000000) (76144559/2000000000) pt160.1 hd7.1 (by norm_num)) (imul_px (-64459763/5000000000) (64459763/5000000000) pt160.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9987006441/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4998830851/5000000000) := sin_encl2 _ (3139/2048) (iadd (9987006441/10000000000) (4998830851/5000000000) (imul_nn (9991918263/10000000000) (249818747/250000000) pt160.2 hd7.1 (by norm_num)) (imul_px (-2455911/5000000000) (2455911/5000000000) pt160.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (251771583/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (509642321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9987006441/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4998830851/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (23077719/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (38525353/2000000000) := imul_nn (23077719/2500000000) (38525353/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3661689333/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (755752473/2000000000) := imul_nn (3661689333/10000000000) (755752473/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1045070047/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2783611617/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2295482541/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2627051197/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp139 rp140 h1 h2
  have hx8r : (58330414685634851951/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29193279803655726353/1024000000000000000) := imul_nn (58330414685634851951/2048000000000000000) (29193279803655726353/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (877895/262144) (885177/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (6887/2048) (3641/262144) (by norm_num) hx8
  have hc8r : (-2446705323/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1944986737/2000000000) := cos_encl2 _ (6887/2048) (isub (-2446705323/2500000000) (-1944986737/2000000000) (imul_py (-9756348021/10000000000) (-2438851739/2500000000) pt161.1 hd8.1 (by norm_num)) (imul_nx (-30473271/10000000000) (30473271/10000000000) pt161.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-232951747/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-64321497/312500000) := sin_encl2 _ (6887/2048) (iadd (-232951747/1000000000) (-64321497/312500000) (imul_py (-2194008501/10000000000) (-2193796873/10000000000) pt161.2 hd8.1 (by norm_num)) (imul_nx (-135508969/10000000000) (135508969/10000000000) pt161.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2446705323/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1944986737/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-232951747/1000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-64321497/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3460165251/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-208022693/625000000) := imul_px (-3460165251/10000000000) (-208022693/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-823609133/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-140889999/2000000000) := imul_px (-823609133/10000000000) (-140889999/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1370025157/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-544751471/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3767355949/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4549652399/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp142 rp143 h1 h2
  have hx9r : (15408586654708012871/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30846835841235701329/1024000000000000000) := imul_nn (15408586654708012871/512000000000000000) (30846835841235701329/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5203031/1048576) (5233577/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (637/128) (15273/1048576) (by norm_num) hx9
  have hc9r : (247023679/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2751717207/10000000000) := cos_encl2 _ (637/128) (isub (247023679/1000000000) (2751717207/10000000000) (imul_nn (2610838509/10000000000) (81597359/312500000) pt162.1 hd9.1 (by norm_num)) (imul_nx (-140601719/10000000000) (140601719/10000000000) pt162.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9691118461/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9614030257/10000000000) := sin_encl2 _ (637/128) (iadd (-9691118461/10000000000) (-9614030257/10000000000) (imul_py (-4826543171/5000000000) (-1206507797/1250000000) pt162.2 hd9.1 (by norm_num)) (imul_px (-38032119/10000000000) (38032119/10000000000) pt162.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (247023679/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2751717207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9691118461/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9614030257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (12431603/156250000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (917239507/10000000000) := imul_nn (12431603/156250000) (917239507/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3230374361/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3096520829/10000000000) := imul_px (-3230374361/10000000000) (-3096520829/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-114880513/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (93122009/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (134245397/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (145313157/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp145 rp146 h1 h2
  have hx10r : (6458981444354972861/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16162996060277967291/512000000000000000) := imul_nn (6458981444354972861/204800000000000000) (16162996060277967291/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (127907/1048576) (159837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (281/2048) (15965/1048576) (by norm_num) hx10
  have hc10r : (9884045707/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9926843581/10000000000) := cos_encl2 _ (281/2048) (isub (9884045707/10000000000) (9926843581/10000000000) (imul_nn (9904870557/10000000000) (9906018731/10000000000) pt163.1 hd10.1 (by norm_num)) (imul_px (-416497/200000000) (416497/200000000) pt163.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (60839379/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1518592519/10000000000) := sin_encl2 _ (281/2048) (iadd (60839379/500000000) (1518592519/10000000000) (imul_nn (683805391/5000000000) (1367769317/10000000000) pt163.2 hd10.1 (by norm_num)) (imul_px (-75411601/5000000000) (75411601/5000000000) pt163.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9884045707/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9926843581/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (60839379/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1518592519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (3015154217/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (784786257/2500000000) := imul_nn (3015154217/10000000000) (784786257/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (371184261/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (480221343/10000000000) := imul_nn (371184261/10000000000) (480221343/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (610187913/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (438954133/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (908165849/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1933352913/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp148 rp149 h1 h2
  have hx11r : (33631680148620410567/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33664051734828853257/1024000000000000000) := imul_nn (33631680148620410567/1024000000000000000) (33664051734828853257/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (748425/524288) (765047/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (739/512) (8311/524288) (by norm_num) hx11
  have hc11r : (1113529011/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1428157279/10000000000) := cos_encl2 _ (739/512) (isub (1113529011/10000000000) (1428157279/10000000000) (imul_nn (1270763303/10000000000) (1270922987/10000000000) pt164.1 hd11.1 (by norm_num)) (imul_px (-39308573/2500000000) (39308573/2500000000) pt164.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4948758037/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (993905559/1000000000) := sin_encl2 _ (739/512) (iadd (4948758037/5000000000) (993905559/1000000000) (imul_nn (9917662713/10000000000) (9918908951/10000000000) pt164.2 hd11.1 (by norm_num)) (imul_px (-20146639/10000000000) (20146639/10000000000) pt164.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (1113529011/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1428157279/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4948758037/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (993905559/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (16169747/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (107651449/2500000000) := imul_nn (16169747/500000000) (107651449/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (359308849/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2996739227/10000000000) := imul_nn (359308849/1250000000) (2996739227/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (86379581/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (197111943/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3782636641/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (246504607/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp151 rp152 h1 h2
  have hx12r : (69704116433176904213/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34885604456386268827/1024000000000000000) := imul_nn (69704116433176904213/2048000000000000000) (34885604456386268827/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2746517/1048576) (2781035/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2699/1024) (17259/1048576) (by norm_num) hx12
  have hc12r : (-8827381559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2166671859/2500000000) := cos_encl2 _ (2699/1024) (isub (-8827381559/10000000000) (-2166671859/2500000000) (imul_py (-4373813481/5000000000) (-8746442033/10000000000) pt165.1 hd12.1 (by norm_num)) (imul_px (-79754597/10000000000) (79754597/10000000000) pt165.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (2350439047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (311843561/625000000) := sin_encl2 _ (2699/1024) (iadd (2350439047/5000000000) (311843561/625000000) (imul_nn (968971871/2000000000) (969103143/2000000000) pt165.2 hd12.1 (by norm_num)) (imul_nx (-143981261/10000000000) (143981261/10000000000) pt165.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8827381559/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2166671859/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (2350439047/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (311843561/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2548247093/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1203289253/5000000000) := imul_px (-2548247093/10000000000) (-1203289253/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (1305346739/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (720172289/5000000000) := imul_nn (1305346739/10000000000) (720172289/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (215899499/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (767830177/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (254399169/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3185218359/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp154 rp155 h1 h2
  have hx13r : (71949394426127262549/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3600932402941505477/102400000000000000) := imul_nn (71949394426127262549/2048000000000000000) (3600932402941505477/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3895887/1048576) (3931569/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1911/512) (17841/1048576) (by norm_num) hx13
  have hc13r : (-419978487/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-820880911/1000000000) := cos_encl2 _ (1911/512) (isub (-419978487/500000000) (-820880911/1000000000) (imul_py (-8304790471/10000000000) (-8303588379/10000000000) pt166.1 hd13.1 (by norm_num)) (imul_nx (-94779269/10000000000) (94779269/10000000000) pt166.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-5711800541/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2714195227/5000000000) := sin_encl2 _ (1911/512) (iadd (-5711800541/10000000000) (-2714195227/5000000000) (imul_py (-2785249327/5000000000) (-5569692341/10000000000) pt166.2 hd13.1 (by norm_num)) (imul_nx (-141301887/10000000000) (141301887/10000000000) pt166.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-419978487/500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-820880911/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-5711800541/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2714195227/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1164811371/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-546818079/2500000000) := imul_px (-1164811371/5000000000) (-546818079/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1584169291/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-723208933/5000000000) := imul_px (-1584169291/10000000000) (-723208933/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2113723243/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-325805981/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3503814089/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1231004713/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp168 rp169 h1 h2
  have hx14r : (925352464412641129/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4631215731310144741/128000000000000000) := imul_nn (925352464412641129/25600000000000000) (4631215731310144741/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1240109/262144) (1249235/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (2431/512) (4563/262144) (by norm_num) hx14
  have hc14r : (18249539/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4243659/80000000) := cos_encl2 _ (2431/512) (isub (18249539/1000000000) (4243659/80000000) (imul_nn (178224689/5000000000) (356503387/10000000000) pt167.1 hd14.1 (by norm_num)) (imul_nx (-43488497/2500000000) (43488497/2500000000) pt167.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9999848711/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499296191/500000000) := sin_encl2 _ (2431/512) (iadd (-9999848711/10000000000) (-499296191/500000000) (imul_py (-9993643247/10000000000) (-2498032321/2500000000) pt167.2 hd14.1 (by norm_num)) (imul_px (-775683/1250000000) (775683/1250000000) pt167.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (18249539/1000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4243659/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9999848711/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-499296191/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (23401809/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (70885387/5000000000) := imul_nn (23401809/5000000000) (70885387/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1336286713/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1280518279/5000000000) := imul_px (-1336286713/5000000000) (-1280518279/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-16535357/80000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-127460297/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (831240663/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1181491147/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (9878173/400000000) (1033459813/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (284632957/250000000) (32396394947/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (163812663/2500000000) (496197709/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (12287523257/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (8853661399/2500000000) := iadd (12287523257/10000000000) (8853661399/2500000000) (iadd (2326454521/2000000000) (835746369/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-708434683/250000000) (-436448827/625000000) hT hS14 (by norm_num)
  have f2 := imul_py (-1181491147/10000000000) (-100658049/2500000000) hM hI14 (by norm_num)
  have f3 := icmul (-9354006991/2500000000) (-8963627953/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (494984793/625000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (31614337879/10000000000) := isub (494984793/625000000) (31614337879/10000000000) (isub (-6983688781/2500000000) (-1160338017/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-70885387/10000000000) (-11335251/5000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-18320438637/5000000000) (-2192371719/625000000) hT hi14 (by norm_num)
  have hY := iadd (-36711762661/10000000000) (-17550309003/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (320529367/5000000000) (971835887/5000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (620251041/5000000000) (1336286713/10000000000) hM hi14 (by norm_num)
  have hYI := isub (-695227979/10000000000) (175792423/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-941104207039/5000000000) (-939219485521/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (4284362793/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-2668421437/1000000000) (-8791774003/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-229005483/2000000000) (0) hwi hi14 (by norm_num)
  have hZ := iadd (-5565848357/2000000000) (-8791774003/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (60739743/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (481075087681/10000000000) (251517009483/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-251517009483/5000000000) (-240507173969/5000000000) g3 g4 (by norm_num)
  have hPR2 : (29672182011/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (53718194939/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4573921729/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (29098771227/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (29672182011/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4573921729/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (1/2) (33/64) (14039/1024) (2241951/8388608) (29672182011/10000000000) (4573921729/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (14039/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (14039/1024) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp171 rp172 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4865546633946774263/512000000000000000) := imul_nn (1214047286749113021/128000000000000000) (4865546633946774263/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3357077/1048576) (3376747/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (411/128) (9835/1048576) (by norm_num) hx2
  have hc2r : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246128547/1250000000) := cos_encl2 _ (411/128) (isub (-1996493001/2000000000) (-1246128547/1250000000) (imul_py (-1995193219/2000000000) (-4987763643/5000000000) pt170.1 hd2.1 (by norm_num)) (imul_nx (-649891/1000000000) (649891/1000000000) pt170.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-149823477/2500000000) := sin_encl2 _ (411/128) (iadd (-786461279/10000000000) (-149823477/2500000000) (imul_py (-692892833/10000000000) (-346431177/5000000000) pt170.2 hd2.1 (by norm_num)) (imul_nx (-46784223/5000000000) (46784223/5000000000) pt170.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1246128547/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-149823477/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3491317277/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6898116951/10000000000) := imul_px (-3491317277/5000000000) (-6898116951/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-550121809/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-414684291/10000000000) := imul_px (-550121809/10000000000) (-414684291/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1508682723/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3101883049/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-550121809/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-414684291/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp174 rp175 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15423417920624076961/1024000000000000000) := imul_nn (1924219423600562267/128000000000000000) (15423417920624076961/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2586155/1048576) (2616789/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5081/2048) (15317/1048576) (by norm_num) hx3
  have hc3r : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1951386813/2500000000) := cos_encl2 _ (5081/2048) (isub (-1996414389/2500000000) (-1951386813/2500000000) (imul_py (-1974005903/2500000000) (-1973795299/2500000000) pt173.1 hd3.1 (by norm_num)) (imul_px (-11204243/1250000000) (11204243/1250000000) pt173.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6251529257/10000000000) := sin_encl2 _ (5081/2048) (iadd (6020193377/10000000000) (6251529257/10000000000) (imul_nn (3067766993/5000000000) (767023581/1250000000) pt173.2 hd3.1 (by norm_num)) (imul_nx (-115340609/10000000000) (115340609/10000000000) pt173.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1951386813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6251529257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2266027413/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1088610683/2500000000) := imul_px (-2266027413/5000000000) (-1088610683/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1679228019/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3547894853/10000000000) := imul_nn (1679228019/5000000000) (3547894853/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-75734469/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1252559683/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2808334229/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1566605281/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp177 rp178 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (973109326788731521/51200000000000000) := imul_nn (2428094573499854937/128000000000000000) (973109326788731521/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31425/262144) (41023/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (283/2048) (4799/262144) (by norm_num) hx4
  have hc4r : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (620618423/625000000) := cos_encl2 _ (283/2048) (isub (9877802113/10000000000) (620618423/625000000) (imul_nn (1980603717/2000000000) (1238084787/1250000000) pt176.1 hd4.1 (by norm_num)) (imul_px (-3152059/1250000000) (3152059/1250000000) pt176.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1558764803/10000000000) := sin_encl2 _ (283/2048) (iadd (5979447/50000000) (1558764803/10000000000) (imul_nn (1377211693/10000000000) (137744251/1000000000) pt176.2 hd4.1 (by norm_num)) (imul_px (-181322293/10000000000) (181322293/10000000000) pt176.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (620618423/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1558764803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2364753179/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2429280161/5000000000) := imul_nn (2364753179/5000000000) (2429280161/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4580749/80000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (762682083/10000000000) := imul_nn (4580749/80000000) (762682083/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1607408489/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3606000639/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1690463927/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (779178529/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp180 rp181 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2259489885267482461/102400000000000000) := imul_nn (5637861007253384001/256000000000000000) (2259489885267482461/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3327019/1048576) (3371989/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3271/1024) (22485/1048576) (by norm_num) hx5
  have hc5r : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246561671/1250000000) := cos_encl2 _ (3271/1024) (isub (-1249674831/1250000000) (-1246561671/1250000000) (imul_py (-1997218791/2000000000) (-9983798061/10000000000) pt179.1 hd5.1 (by norm_num)) (imul_nx (-11304693/10000000000) (11304693/10000000000) pt179.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889557/156250000) := sin_encl2 _ (3271/1024) (iadd (-741323811/10000000000) (-4889557/156250000) (imul_py (-527188333/10000000000) (-263533563/5000000000) pt179.2 hd5.1 (by norm_num)) (imul_nx (-107067739/5000000000) (107067739/5000000000) pt179.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1246561671/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4889557/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2179971241/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2120536599/5000000000) := imul_px (-2179971241/5000000000) (-2120536599/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-323297019/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-33270667/2500000000) := imul_px (-323297019/10000000000) (-33270667/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-8946293/78125000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-635072559/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (611526167/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3762809977/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp183 rp184 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5030902237701031771/204800000000000000) := imul_nn (6276533420702604863/256000000000000000) (5030902237701031771/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2971743/524288) (2996641/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11657/2048) (12449/524288) (by norm_num) hx6
  have hc6r : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8434578667/10000000000) := cos_encl2 _ (11657/2048) (isub (2041879477/2500000000) (8434578667/10000000000) (imul_nn (4149939039/5000000000) (8302218497/10000000000) pt182.1 hd6.1 (by norm_num)) (imul_nx (-13236017/1000000000) (13236017/1000000000) pt182.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343906759/2500000000) := sin_encl2 _ (11657/2048) (iadd (-1442865973/2500000000) (-1343906759/2500000000) (imul_py (-2787165587/5000000000) (-2786379877/5000000000) pt182.2 hd6.1 (by norm_num)) (imul_px (-98566359/5000000000) (98566359/5000000000) pt182.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8434578667/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1343906759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (630560971/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3348338323/10000000000) := imul_nn (630560971/2000000000) (3348338323/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2291141561/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-518771529/2500000000) := imul_px (-2291141561/10000000000) (-518771529/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2007679351/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (678316441/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (383244637/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1687723861/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp186 rp187 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6829658145650011989/256000000000000000) := imul_nn (6816523252137489637/256000000000000000) (6829658145650011989/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1566887/1048576) (1620825/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3113/2048) (26969/1048576) (by norm_num) hx7
  have hc7r : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30576589/400000000) := cos_encl2 _ (3113/2048) (isub (250516979/10000000000) (30576589/400000000) (imul_nn (101476383/2000000000) (507549789/10000000000) pt185.1 hd7.1 (by norm_num)) (imul_px (-32108117/1250000000) (32108117/1250000000) pt185.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000033071/2000000000) := sin_encl2 _ (3113/2048) (iadd (2492688529/2500000000) (2000033071/2000000000) (imul_nn (2495952029/2500000000) (1997422271/2000000000) pt185.2 hd7.1 (by norm_num)) (imul_px (-6527/5000000) (6527/5000000) pt185.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (30576589/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2000033071/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (22275047/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (140134661/5000000000) := imul_nn (22275047/2500000000) (140134661/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (88656273/250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3666516969/10000000000) := imul_nn (88656273/250000000) (3666516969/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2096779539/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1496767543/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2156370097/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (535424083/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp189 rp190 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29193279803655726353/1024000000000000000) := imul_nn (7284283720501190203/256000000000000000) (29193279803655726353/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482833/1048576) (3540783/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6859/2048) (28975/1048576) (by norm_num) hx8
  have hc8r : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1215595071/1250000000) := cos_encl2 _ (6859/2048) (isub (-9842366479/10000000000) (-1215595071/1250000000) (imul_py (-4892715741/5000000000) (-1956339113/2000000000) pt188.1 hd8.1 (by norm_num)) (imul_nx (-56934997/10000000000) (56934997/10000000000) pt188.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-894617689/5000000000) := sin_encl2 _ (6859/2048) (iadd (-116540903/500000000) (-894617689/5000000000) (imul_py (-2060420037/10000000000) (-2059633401/10000000000) pt188.2 hd8.1 (by norm_num)) (imul_nx (-270398023/10000000000) (270398023/10000000000) pt188.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1215595071/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-894617689/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3368557451/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1610950449/5000000000) := imul_px (-3368557451/10000000000) (-1610950449/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-797724263/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-29639491/500000000) := imul_px (-797724263/10000000000) (-29639491/500000000) hp8 hs8 (by norm_num)
  have hS8 : (-158972239/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-57091453/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3515015931/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (476145101/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp192 rp193 h1 h2
  have hx9r : (1924219423601374963/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30846835841235701329/1024000000000000000) := imul_nn (1924219423601374963/64000000000000000) (30846835841235701329/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5172311/1048576) (5233577/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5081/1024) (30633/1048576) (by norm_num) hx9
  have hc9r : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (688132307/2500000000) := cos_encl2 _ (5081/1024) (isub (2185292549/10000000000) (688132307/2500000000) (imul_nn (2468384001/10000000000) (154339861/625000000) pt191.1 hd9.1 (by norm_num)) (imul_nx (-70772863/2500000000) (70772863/2500000000) pt191.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1201752633/1250000000) := sin_encl2 _ (5081/1024) (iadd (-9762440013/10000000000) (-1201752633/1250000000) (imul_py (-9690298091/10000000000) (-4843081493/5000000000) pt191.2 hd9.1 (by norm_num)) (imul_px (-36070961/5000000000) (36070961/5000000000) pt191.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (688132307/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1201752633/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (42505783/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (886545159/10000000000) := imul_nn (42505783/625000000) (886545159/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1572162039/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-74800327/250000000) := imul_px (-1572162039/5000000000) (-74800327/250000000) hp9 hs9 (by norm_num)
  have hS9 : (-73960673/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (658179347/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (370691853/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (176943793/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp195 rp196 h1 h2
  have hx10r : (806595558075486433/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16162996060277967291/512000000000000000) := imul_nn (806595558075486433/25600000000000000) (16162996060277967291/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (96163/1048576) (159837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (125/1024) (31837/1048576) (by norm_num) hx10
  have hc10r : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992511567/2000000000) := cos_encl2 _ (125/1024) (isub (4942020251/5000000000) (1992511567/2000000000) (imul_nn (992101167/1000000000) (9925586667/10000000000) pt194.1 hd10.1 (by norm_num)) (imul_px (-1155349/312500000) (1155349/312500000) pt194.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519035679/10000000000) := sin_encl2 _ (125/1024) (iadd (457875263/5000000000) (1519035679/10000000000) (imul_nn (1217112471/10000000000) (608836867/5000000000) pt194.2 hd10.1 (by norm_num)) (imul_px (-60272389/2000000000) (60272389/2000000000) pt194.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1992511567/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519035679/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2908601723/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3039107519/10000000000) := imul_nn (2908601723/10000000000) (3039107519/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (53896047/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (231693147/5000000000) := imul_nn (53896047/2000000000) (231693147/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2316916339/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1848643433/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (80021511/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (69775757/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp198 rp199 h1 h2
  have hx11r : (4199913570304705651/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33664051734828853257/1024000000000000000) := imul_nn (4199913570304705651/128000000000000000) (33664051734828853257/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1463701/1048576) (1530475/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (731/512) (33387/1048576) (by norm_num) hx11
  have hc11r : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (870447479/5000000000) := cos_encl2 _ (731/512) (isub (277467829/2500000000) (870447479/5000000000) (imul_nn (1425021779/10000000000) (285148899/2000000000) pt197.1 hd11.1 (by norm_num)) (imul_px (-315150463/10000000000) (315150463/10000000000) pt197.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (397729479/400000000) := sin_encl2 _ (731/512) (iadd (9847427391/10000000000) (397729479/400000000) (imul_nn (9892823559/10000000000) (9897840807/10000000000) pt197.2 hd11.1 (by norm_num)) (imul_px (-5674521/1250000000) (5674521/1250000000) pt197.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (870447479/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (397729479/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (77619803/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (126399311/2500000000) := imul_nn (77619803/2500000000) (126399311/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (344344143/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2887752179/10000000000) := imul_nn (344344143/1250000000) (2887752179/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2627395551/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (420288411/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (212182827/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (5120576403/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp201 rp202 h1 h2
  have hx12r : (8704627994204081689/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34885604456386268827/1024000000000000000) := imul_nn (8704627994204081689/256000000000000000) (34885604456386268827/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (169491/65536) (173805/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (1341/512) (2157/65536) (by norm_num) hx12
  have hc12r : (-1766044229/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-849704917/1000000000) := cos_encl2 _ (1341/512) (isub (-1766044229/2000000000) (-849704917/1000000000) (imul_py (-4332991039/5000000000) (-8661288237/10000000000) pt200.1 hd12.1 (by norm_num)) (imul_px (-164239067/10000000000) (164239067/10000000000) pt200.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (940427501/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2637645433/5000000000) := sin_encl2 _ (1341/512) (iadd (940427501/2000000000) (2637645433/5000000000) (imul_nn (623420347/1250000000) (998013119/2000000000) pt200.2 hd12.1 (by norm_num)) (imul_nx (-285225271/10000000000) (285225271/10000000000) pt200.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1766044229/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-849704917/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (940427501/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2637645433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2451991419/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2269618357/10000000000) := imul_px (-2451991419/10000000000) (-2269618357/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1255972207/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (292970419/2000000000) := imul_nn (1255972207/10000000000) (292970419/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (43851033/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1933265753/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4650897439/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (3292714249/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp204 rp205 h1 h2
  have hx13r : (8985017599184478297/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3600932402941505477/102400000000000000) := imul_nn (8985017599184478297/256000000000000000) (3600932402941505477/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3860641/1048576) (3931999/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3805/1024) (35679/1048576) (by norm_num) hx13
  have hc13r : (-268154569/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-512902183/625000000) := cos_encl2 _ (3805/1024) (isub (-268154569/312500000) (-512902183/625000000) (imul_py (-8396120781/10000000000) (-1678252071/2000000000) pt203.1 hd13.1 (by norm_num)) (imul_nx (-184825427/10000000000) (184825427/10000000000) pt203.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-571755249/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2571516389/5000000000) := sin_encl2 _ (3805/1024) (iadd (-571755249/1000000000) (-2571516389/5000000000) (imul_py (-5431864859/10000000000) (-5428720409/10000000000) pt203.2 hd13.1 (by norm_num)) (imul_nx (-285687631/10000000000) (285687631/10000000000) pt203.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-268154569/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-512902183/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-571755249/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2571516389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-571608099/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1050369059/5000000000) := imul_px (-571608099/2500000000) (-1050369059/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1523468033/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-65827397/500000000) := imul_px (-1523468033/10000000000) (-65827397/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-263878533/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-33494473/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1563714703/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2634440279/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp207 rp208 h1 h2
  have hx14r : (115557722820487037/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4631215731310144741/128000000000000000) := imul_nn (115557722820487037/3200000000000000) (4631215731310144741/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1230893/262144) (1249235/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1211/256) (9171/262144) (by norm_num) hx14
  have hc14r : (-338223/20000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (530576557/10000000000) := cos_encl2 _ (1211/256) (isub (-338223/20000000) (530576557/10000000000) (imul_nn (18067721/1000000000) (180787847/10000000000) pt206.1 hd14.1 (by norm_num)) (imul_nx (-34978871/1000000000) (34978871/1000000000) pt206.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2501172611/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9985922257/10000000000) := sin_encl2 _ (1211/256) (iadd (-2501172611/2500000000) (-9985922257/10000000000) (imul_py (-1999673131/2000000000) (-4996123523/5000000000) pt206.2 hd14.1 (by norm_num)) (imul_px (-6324789/10000000000) (6324789/10000000000) pt206.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-338223/20000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (530576557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2501172611/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9985922257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-21685587/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (27214859/2000000000) := imul_px (-21685587/5000000000) (27214859/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2565852517/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2457578407/10000000000) := imul_px (-2565852517/10000000000) (-2457578407/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1077199719/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3139807/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (561576889/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (2811302151/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp210 rp211 h1 h2
  have hx15r : (9486299854457752313/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (148509049895650301/4000000000000000) := imul_nn (9486299854457752313/256000000000000000) (148509049895650301/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (5913893/1048576) (5989083/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (1453/256) (37595/1048576) (by norm_num) hx15
  have hc15r : (1000177169/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8415952673/10000000000) := cos_encl2 _ (1453/256) (isub (1000177169/1250000000) (8415952673/10000000000) (imul_nn (8206046169/10000000000) (513207741/625000000) pt209.1 hd15.1 (by norm_num)) (imul_nx (-204628817/10000000000) (204628817/10000000000) pt209.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-6001781493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2704652823/5000000000) := sin_encl2 _ (1453/256) (iadd (-6001781493/10000000000) (-2704652823/5000000000) (imul_py (-5707377729/10000000000) (-570370941/1000000000) pt209.2 hd15.1 (by norm_num)) (imul_px (-73600941/2500000000) (73600941/2500000000) pt209.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1000177169/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (8415952673/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-6001781493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2704652823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (237289321/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1041481427/5000000000) := imul_nn (237289321/1250000000) (1041481427/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1485451309/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-256668619/2000000000) := imul_px (-1485451309/10000000000) (-256668619/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (-25608487/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (128222799/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-46193721/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (95497441/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp213 rp214 h1 h2
  have hx16r : (4856189147001331763/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9731093267884212591/256000000000000000) := imul_nn (4856189147001331763/128000000000000000) (9731093267884212591/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (251401/1048576) (328183/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (283/1024) (38391/1048576) (by norm_num) hx16
  have hc16r : (9514180569/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9720432239/10000000000) := cos_encl2 _ (283/1024) (isub (9514180569/10000000000) (9720432239/10000000000) (imul_nn (9614082381/10000000000) (9620530427/10000000000) pt212.1 hd16.1 (by norm_num)) (imul_px (-24975453/2500000000) (24975453/2500000000) pt212.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2374564381/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3080856759/10000000000) := sin_encl2 _ (283/1024) (iadd (2374564381/10000000000) (3080856759/10000000000) (imul_nn (545359231/2000000000) (545724997/2000000000) pt212.2 hd16.1 (by norm_num)) (imul_px (-176115887/5000000000) (176115887/5000000000) pt212.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (9514180569/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (9720432239/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2374564381/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3080856759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1090566983/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (290885129/1250000000) := imul_nn (1090566983/5000000000) (290885129/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (272185449/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (737560137/10000000000) := imul_nn (272185449/5000000000) (737560137/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (240631137/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (547330727/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-189751761/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (2265519193/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp216 rp217 h1 h2
  have hx17r : (2481186586056407957/64000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (39775482137217781329/1024000000000000000) := imul_nn (2481186586056407957/64000000000000000) (39775482137217781329/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (280343/262144) (300009/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (2267/2048) (9833/262144) (by norm_num) hx17
  have hc17r : (4135449677/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2404761397/5000000000) := cos_encl2 _ (2267/2048) (isub (4135449677/10000000000) (2404761397/5000000000) (imul_nn (4470912491/10000000000) (223702999/500000000) pt215.1 hd17.1 (by norm_num)) (imul_px (-167731407/5000000000) (167731407/5000000000) pt215.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (8769196423/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (71180713/78125000) := sin_encl2 _ (2267/2048) (iadd (8769196423/10000000000) (71180713/78125000) (imul_nn (8937018047/10000000000) (223582741/250000000) pt215.2 hd17.1 (by norm_num)) (imul_px (-20977703/1250000000) (20977703/1250000000) pt215.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (4135449677/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (2404761397/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (8769196423/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (71180713/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (91800797/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (223193729/2000000000) := imul_nn (91800797/1000000000) (223193729/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1946630437/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2114084337/10000000000) := imul_nn (1946630437/10000000000) (2114084337/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1421528533/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (5494614461/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (313425383/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (437960353/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp219 rp220 h1 h2
  have hx18r : (1265621533488371209/32000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2028896455455841267/51200000000000000) := imul_nn (1265621533488371209/32000000000000000) (2028896455455841267/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (121341/65536) (126339/65536) hx18r (by norm_num)
  have hd18 := dtrig _ (1935/1024) (2499/65536) (by norm_num) hx18
  have hc18r : (-3496864549/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-69259779/250000000) := cos_encl2 _ (1935/1024) (isub (-3496864549/10000000000) (-69259779/250000000) (imul_py (-626953473/2000000000) (-391561043/1250000000) pt218.1 hd18.1 (by norm_num)) (imul_px (-11315537/312500000) (11315537/312500000) pt218.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1873904211/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1201936607/1250000000) := sin_encl2 _ (1935/1024) (iadd (1873904211/2000000000) (1201936607/1250000000) (imul_nn (2372263777/2500000000) (9495958803/10000000000) pt218.2 hd18.1 (by norm_num)) (imul_nx (-119534053/10000000000) (119534053/10000000000) pt218.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-3496864549/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-69259779/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1873904211/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1201936607/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-19695601/250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-59659177/1000000000) := imul_px (-19695601/250000000) (-59659177/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (2017685889/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1083158401/5000000000) := imul_nn (2017685889/10000000000) (1083158401/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (1027616513/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (4898022691/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (896203201/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1636480083/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-2372479741/10000000000) (-12042381/125000000) hM hS18 (by norm_num)
  have e2 := imul_nn (49053122079/10000000000) (22436078013/2500000000) hT hI18 (by norm_num)
  have e3 := icmul (-177260409/125000000) (-536932593/500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (16249904809/5000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (4877641857/625000000) := iadd (16249904809/5000000000) (4877641857/625000000) (iadd (23340321169/5000000000) (22195230393/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (28122973789/10000000000) (13430339953/2000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-3170680161/10000000000) (-1680381001/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (18159173001/5000000000) (9748425609/2500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-4595173823/5000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (8501008481/2500000000) := isub (-4595173823/5000000000) (8501008481/2500000000) (isub (2980335479/1000000000) (35161189963/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (34956549/1250000000) (38160227/1000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (1380459701/500000000) (14850059367/5000000000) hT hi18 (by norm_num)
  have hY := iadd (6972211603/2500000000) (7520430251/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2160207363/2000000000) (-1632703883/2000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-1049309701/10000000000) (-47289513/500000000) hM hi18 (by norm_num)
  have hYI := isub (-1971049311/2000000000) (-3557104857/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-941101765633/5000000000) (-1874824371337/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2138061523/5000000000) (4284362793/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (111850479013/10000000000) (148284519011/10000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (53924207/625000000) (1856257421/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (4508530653/400000000) (9383798527/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-675064801/10000000000) (-255109981/10000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-407744913457/10000000000) (-378280667839/10000000000) hw hi18 (by norm_num)
  have hZI := isub (188802801519/5000000000) (101872450869/2500000000) g3 g4 (by norm_num)
  have hPR2 : (17980769793/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (32396471347/5000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-3885068701/10000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (4081818407/1000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17980769793/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 18 σ t (33/64) (17/32) (14039/1024) (3779813/16777216) (17980769793/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (14039/1024) ≤ t) (h4 : t ≤ (28105/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14039/1024) ≤ t ∧ t ≤ (28105/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp121 rp122 h1 h2
  have hx2r : (4865546633933998773/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1948090150966223957/204800000000000000) := imul_nn (4865546633933998773/512000000000000000) (1948090150966223957/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3376241/1048576) (3386255/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1651/512) (5007/1048576) (by norm_num) hx2
  have hc2r : (-9969520443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992297551/2000000000) := cos_encl2 _ (1651/512) (isub (-9969520443/10000000000) (-1992297551/2000000000) (imul_py (-4982780453/5000000000) (-2491361823/2500000000) pt221.1 hd2.1 (by norm_num)) (imul_nx (-3959537/10000000000) (3959537/10000000000) pt221.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-438400007/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-781618509/10000000000) := sin_encl2 _ (1651/512) (iadd (-438400007/5000000000) (-781618509/10000000000) (imul_py (-829213989/10000000000) (-414602267/5000000000) pt221.2 hd2.1 (by norm_num)) (imul_nx (-1903441/400000000) (1903441/400000000) pt221.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9969520443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1992297551/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-438400007/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-781618509/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-7049517173/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6967958207/10000000000) := imul_px (-7049517173/10000000000) (-6967958207/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-309995691/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-273367053/5000000000) := imul_px (-309995691/5000000000) (-273367053/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2950482827/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3032041793/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-309995691/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-273367053/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp124 rp125 h1 h2
  have hx3r : (7711708960299255971/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6175299674608443379/409600000000000000) := imul_nn (7711708960299255971/512000000000000000) (6175299674608443379/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2616783/1048576) (2632241/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2563/1024) (7729/1048576) (by norm_num) hx3
  have hc3r : (-2018218749/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7984777119/10000000000) := cos_encl2 _ (2563/1024) (isub (-2018218749/2500000000) (-7984777119/10000000000) (imul_py (-8028935113/10000000000) (-4014358501/5000000000) pt222.1 hd3.1 (by norm_num)) (imul_px (-43939883/10000000000) (43939883/10000000000) pt222.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (737735247/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6020405657/10000000000) := sin_encl2 _ (2563/1024) (iadd (737735247/1250000000) (6020405657/10000000000) (imul_nn (2980531423/5000000000) (5961224787/10000000000) pt222.2 hd3.1 (by norm_num)) (imul_nx (-5918087/1000000000) (5918087/1000000000) pt222.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2018218749/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7984777119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (737735247/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6020405657/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-582609739/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-566444097/1250000000) := imul_px (-582609739/1250000000) (-566444097/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (41868247/125000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3475883841/10000000000) := imul_nn (41868247/125000000) (3475883841/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-342079017/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1499510983/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1364734189/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (585829947/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp127 rp128 h1 h2
  have hx4r : (9731093267874525681/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (389618030192995219/20480000000000000) := imul_nn (9731093267874525681/512000000000000000) (389618030192995219/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (20485/131072) (22907/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (339/2048) (1211/131072) (by norm_num) hx4
  have hc4r : (2461917843/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9878539663/10000000000) := cos_encl2 _ (339/2048) (isub (2461917843/2500000000) (9878539663/10000000000) (imul_nn (9862895027/10000000000) (1232914501/1250000000) pt223.1 hd4.1 (by norm_num)) (imul_px (-3044731/2000000000) (3044731/2000000000) pt223.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (31130509/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (347770803/2000000000) := sin_encl2 _ (339/2048) (iadd (31130509/200000000) (347770803/2000000000) (imul_nn (205956821/1250000000) (1647724897/10000000000) pt223.2 hd4.1 (by norm_num)) (imul_px (-45564559/5000000000) (45564559/5000000000) pt223.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2461917843/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9878539663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (31130509/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (347770803/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (963665323/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (493927101/1000000000) := imul_nn (963665323/2000000000) (493927101/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (380792967/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (173885443/2000000000) := imul_nn (380792967/5000000000) (173885443/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (310793153/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3439760027/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (436381789/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (75971539/200000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp130 rp131 h1 h2
  have hx5r : (22594898852649231513/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (904665050579707879/40960000000000000) := imul_nn (22594898852649231513/1024000000000000000) (904665050579707879/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1685991/524288) (1697305/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (413/128) (5657/524288) (by norm_num) hx5
  have hc5r : (-199461589/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1244273153/1250000000) := cos_encl2 _ (413/128) (isub (-199461589/200000000) (-1244273153/1250000000) (imul_py (-9963922341/10000000000) (-9963342333/10000000000) pt224.1 hd5.1 (by norm_num)) (imul_nx (-9157109/10000000000) (9157109/10000000000) pt224.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-47809291/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370558769/5000000000) := sin_encl2 _ (413/128) (iadd (-47809291/500000000) (-370558769/5000000000) (imul_py (-848676381/10000000000) (-848626977/10000000000) pt224.2 hd5.1 (by norm_num)) (imul_nx (-107509439/10000000000) (107509439/10000000000) pt224.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-199461589/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1244273153/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-47809291/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-370558769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4460098449/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-271318363/625000000) := imul_px (-4460098449/10000000000) (-271318363/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-85523893/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-8080171/250000000) := imul_px (-85523893/2000000000) (-8080171/250000000) hp5 hs5 (by norm_num)
  have hS5 : (-1352166919/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-901333781/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3063434847/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (347537011/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp133 rp134 h1 h2
  have hx6r : (25154511188479551719/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2014295995307179969/81920000000000000) := imul_nn (25154511188479551719/1024000000000000000) (2014295995307179969/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5992695/1048576) (6017801/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11729/2048) (12553/1048576) (by norm_num) hx6
  have hc6r : (26341293/31250000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8556218897/10000000000) := cos_encl2 _ (11729/2048) (isub (26341293/31250000) (8556218897/10000000000) (imul_nn (8492412031/10000000000) (4246510313/5000000000) pt225.1 hd6.1 (by norm_num)) (imul_nx (-63198271/10000000000) (63198271/10000000000) pt225.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1345186481/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2588509843/5000000000) := sin_encl2 _ (11729/2048) (iadd (-1345186481/2500000000) (-2588509843/5000000000) (imul_py (-105581439/200000000) (-263934683/500000000) pt225.2 hd6.1 (by norm_num)) (imul_px (-50836987/5000000000) (50836987/5000000000) pt225.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (26341293/31250000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8556218897/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1345186481/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2588509843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1673103031/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (698612577/2000000000) := imul_nn (1673103031/5000000000) (698612577/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2196681047/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-256894877/1250000000) := imul_px (-2196681047/10000000000) (-256894877/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (1994039143/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (161983069/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4333769/50000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (710105547/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp136 rp137 h1 h2
  have hx7r : (27318632582574426781/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2734490236961230671/102400000000000000) := imul_nn (27318632582574426781/1024000000000000000) (2734490236961230671/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1620687/1048576) (1647921/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (399/256) (13617/1048576) (by norm_num) hx7
  have hc7r : (-1567943/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (31484363/1250000000) := cos_encl2 _ (399/256) (isub (-1567943/2000000000) (31484363/1250000000) (imul_nn (122012449/10000000000) (6101137/500000000) pt226.1 hd7.1 (by norm_num)) (imul_px (-32463041/2500000000) (32463041/2500000000) pt226.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4998413871/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000168021/2000000000) := sin_encl2 _ (399/256) (iadd (4998413871/5000000000) (2000168021/2000000000) (imul_nn (156225193/156250000) (1999851099/2000000000) pt226.2 hd7.1 (by norm_num)) (imul_px (-158461/1000000000) (158461/1000000000) pt226.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1567943/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (31484363/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4998413871/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2000168021/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-592627/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (47599901/5000000000) := imul_px (-592627/2000000000) (47599901/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3665290267/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3779963689/10000000000) := imul_nn (3665290267/10000000000) (3779963689/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (248884501/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1343464453/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4532044067/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5200174783/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp139 rp140 h1 h2
  have hx8r : (29193279803630091139/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11688540905787366467/409600000000000000) := imul_nn (29193279803630091139/1024000000000000000) (11688540905787366467/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1770163/524288) (1784653/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6943/2048) (7245/524288) (by norm_num) hx8
  have hc8r : (-9726709127/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9657797399/10000000000) := cos_encl2 _ (6943/2048) (isub (-9726709127/10000000000) (-9657797399/10000000000) (imul_py (-2423178997/2500000000) (-4845895269/5000000000) pt227.1 hd8.1 (by norm_num)) (imul_nx (-33993139/10000000000) (33993139/10000000000) pt227.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2593871373/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1162877119/5000000000) := sin_encl2 _ (6943/2048) (iadd (-2593871373/10000000000) (-1162877119/5000000000) (imul_py (-1229965121/5000000000) (-2459695369/10000000000) pt227.2 hd8.1 (by norm_num)) (imul_nx (-133941131/10000000000) (133941131/10000000000) pt227.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9726709127/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9657797399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2593871373/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1162877119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1719456191/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3305385663/10000000000) := imul_px (-1719456191/5000000000) (-3305385663/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-91707239/1000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-99498809/1250000000) := imul_px (-91707239/1000000000) (-99498809/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-723918187/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-618456757/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3614971677/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4404184311/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp142 rp143 h1 h2
  have hx9r : (7711708960302513019/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12350599349211900931/409600000000000000) := imul_nn (7711708960302513019/256000000000000000) (12350599349211900931/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5233073/1048576) (5263951/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10251/2048) (15439/1048576) (by norm_num) hx9
  have hc9r : (1373404421/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3029048929/10000000000) := cos_encl2 _ (10251/2048) (isub (1373404421/5000000000) (3029048929/10000000000) (imul_nn (1443886179/5000000000) (2888085413/10000000000) pt228.1 hd9.1 (by norm_num)) (imul_nx (-35240879/2500000000) (35240879/2500000000) pt228.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2404098067/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9530307453/10000000000) := sin_encl2 _ (10251/2048) (iadd (-2404098067/2500000000) (-9530307453/10000000000) (imul_py (-478693437/500000000) (-9572830981/10000000000) pt228.2 hd9.1 (by norm_num)) (imul_px (-5315441/1250000000) (5315441/1250000000) pt228.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1373404421/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3029048929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2404098067/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9530307453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (176940379/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (504841729/5000000000) := imul_nn (176940379/2000000000) (504841729/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1602732809/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-3069555093/10000000000) := imul_px (-1602732809/5000000000) (-3069555093/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-563134479/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (391226701/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (409506059/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (667314609/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp145 rp146 h1 h2
  have hx10r : (3232599212053027129/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6471415403862273249/204800000000000000) := imul_nn (3232599212053027129/102400000000000000) (6471415403862273249/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (39891/262144) (47917/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (343/2048) (4013/262144) (by norm_num) hx10
  have hc10r : (983340479/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9885597841/10000000000) := cos_encl2 _ (343/2048) (isub (983340479/1000000000) (9885597841/10000000000) (imul_nn (4929461823/5000000000) (1972015797/2000000000) pt229.1 hd10.1 (by norm_num)) (imul_px (-3189857/1250000000) (3189857/1250000000) pt229.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (303169773/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1817927869/10000000000) := sin_encl2 _ (343/2048) (iadd (303169773/2000000000) (1817927869/10000000000) (imul_nn (1666790703/10000000000) (1666986031/10000000000) pt229.2 hd10.1 (by norm_num)) (imul_px (-75470919/5000000000) (75470919/5000000000) pt229.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (983340479/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9885597841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (303169773/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1817927869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (374963259/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1563050987/5000000000) := imul_nn (374963259/1250000000) (1563050987/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (92482739/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (35929971/625000000) := imul_nn (92482739/2000000000) (35929971/625000000) hp10 hs10 (by norm_num)
  have hS10 : (2436571593/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (140693147/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (435959877/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (954754377/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp148 rp149 h1 h2
  have hx11r : (16832025867401587963/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13478569328404657323/409600000000000000) := imul_nn (16832025867401587963/512000000000000000) (13478569328404657323/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (764999/524288) (781753/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3021/2048) (8377/524288) (by norm_num) hx11
  have hc11r : (99544647/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (222914833/2000000000) := cos_encl2 _ (3021/2048) (isub (99544647/1250000000) (222914833/2000000000) (imul_nn (191080937/2000000000) (1866263/19531250) pt230.1 hd11.1 (by norm_num)) (imul_px (-159047509/10000000000) (159047509/10000000000) pt230.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9937705867/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (996951103/1000000000) := sin_encl2 _ (3021/2048) (iadd (9937705867/10000000000) (996951103/1000000000) (imul_nn (4976486569/5000000000) (9954243759/10000000000) pt230.2 hd11.1 (by norm_num)) (imul_px (-15267271/10000000000) (15267271/10000000000) pt230.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (99544647/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (222914833/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9937705867/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (996951103/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (289101/12500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (84014223/2500000000) := imul_nn (289101/12500000) (84014223/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2886142851/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (3005921891/10000000000) := imul_nn (2886142851/10000000000) (3005921891/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2667852393/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3853385567/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (751612521/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (983086129/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp151 rp152 h1 h2
  have hx12r : (34885604456360577457/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (13967660278463367553/409600000000000000) := imul_nn (34885604456360577457/1024000000000000000) (13967660278463367553/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (695217/262144) (703823/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5465/2048) (4303/262144) (by norm_num) hx12
  have hc12r : (-8976236461/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412720439/5000000000) := cos_encl2 _ (5465/2048) (isub (-8976236461/10000000000) (-4412720439/5000000000) (imul_py (-139084973/156250000) (-8900239067/10000000000) pt231.1 hd12.1 (by norm_num)) (imul_px (-74798189/10000000000) (74798189/10000000000) pt231.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4410068939/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (940582137/2000000000) := sin_encl2 _ (5465/2048) (iadd (4410068939/10000000000) (940582137/2000000000) (imul_nn (911236573/2000000000) (4556796759/10000000000) pt231.2 hd12.1 (by norm_num)) (imul_nx (-73056963/5000000000) (73056963/5000000000) pt231.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8976236461/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4412720439/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4410068939/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (940582137/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-647804457/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-490132279/2000000000) := imul_px (-647804457/2500000000) (-490132279/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (48983777/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (84850887/625000000) := imul_nn (48983777/400000000) (84850887/625000000) hp12 hs12 (by norm_num)
  have hS12 : (15326913/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (350681043/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (498265703/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6273044837/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp154 rp155 h1 h2
  have hx13r : (36009324029389349361/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1441758033829631903/40960000000000000) := imul_nn (36009324029389349361/1024000000000000000) (1441758033829631903/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1965543/524288) (1983513/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (7713/2048) (8985/524288) (by norm_num) hx13
  have hc13r : (-821263963/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4005519597/5000000000) := cos_encl2 _ (7713/2048) (isub (-821263963/1000000000) (-4005519597/5000000000) (imul_py (-4056217529/5000000000) (-4055621883/5000000000) pt232.1 hd13.1 (by norm_num)) (imul_nx (-25051143/2500000000) (25051143/2500000000) pt232.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1496527901/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1141439763/2000000000) := sin_encl2 _ (7713/2048) (iadd (-1496527901/2500000000) (-1141439763/2000000000) (imul_py (-233883381/400000000) (-2923112947/5000000000) pt232.2 hd13.1 (by norm_num)) (imul_nx (-139027079/10000000000) (139027079/10000000000) pt232.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-821263963/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4005519597/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1496527901/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1141439763/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-227777763/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-85383027/400000000) := imul_px (-227777763/1000000000) (-85383027/400000000) hp13 hc13 (by norm_num)
  have hi13 : (-415062383/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1520707547/10000000000) := imul_px (-415062383/2500000000) (-1520707547/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-440228613/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-731851503/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1661203749/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (475233729/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp168 rp169 h1 h2
  have hx14r : (463121573130692981/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1854267656221548799/51200000000000000) := imul_nn (463121573130692981/12800000000000000) (1854267656221548799/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2498329/524288) (2516711/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (9795/2048) (9191/524288) (by norm_num) hx14
  have hc14r : (131925007/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (438775089/5000000000) := cos_encl2 _ (9795/2048) (isub (131925007/2500000000) (438775089/5000000000) (imul_nn (175642779/2500000000) (70267909/1000000000) pt233.1 hd14.1 (by norm_num)) (imul_nx (-10929443/625000000) (10929443/625000000) pt233.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-998759983/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992286099/2000000000) := sin_encl2 _ (9795/2048) (iadd (-998759983/1000000000) (-1992286099/2000000000) (imul_py (-1995056311/2000000000) (-997374877/1000000000) pt233.2 hd14.1 (by norm_num)) (imul_px (-492731/400000000) (492731/400000000) pt233.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (131925007/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (438775089/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-998759983/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1992286099/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (16917051/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (234535277/10000000000) := imul_nn (16917051/1250000000) (234535277/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2669299773/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1277377443/5000000000) := imul_px (-2669299773/10000000000) (-1277377443/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2065806657/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-248658113/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (26124309/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (549395601/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (120443773/5000000000) (1032903329/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (8954081397/10000000000) (603154819/200000000) hT hI14 (by norm_num)
  have e3 := icmul (118419357/625000000) (1641746939/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (2217935731/2000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (34474138157/10000000000) := iadd (2217935731/2000000000) (34474138157/10000000000) (iadd (9194968943/10000000000) (31190644279/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-221479401/78125000) (-426136627/625000000) hT hS14 (by norm_num)
  have f2 := imul_py (-549395601/5000000000) (-158174527/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (-18685098411/5000000000) (-8941642101/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (773355413/1000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (3956350249/1250000000) := isub (773355413/1000000000) (3956350249/1250000000) (isub (-14016507137/5000000000) (-571939483/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-117267639/10000000000) (-16388393/2500000000) hM hr14 (by norm_num)
  have u2 := imul_px (-36631186583/10000000000) (-35025589691/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-18374227111/5000000000) (-35091143263/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1855456867/10000000000) (100580047/312500000) hT hr14 (by norm_num)
  have v2 := imul_nx (1237459397/10000000000) (1334649887/10000000000) hM hi14 (by norm_num)
  have hYI := isub (26040349/500000000) (1981102107/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-235728135407/1250000000) (-1882052164077/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (4288482667/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-11057312707/2500000000) (-5094203591/2000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-1144724581/10000000000) (0) hwi hi14 (by norm_num)
  have hZ := iadd (-45373975409/10000000000) (-5094203591/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (6286253/625000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (120204549047/2500000000) (251691623333/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-251691623333/5000000000) (-24035880807/500000000) g3 g4 (by norm_num)
  have hPR2 : (28365167099/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (26348376033/5000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1873337113/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (28528984121/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (28365167099/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1873337113/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (1/2) (33/64) (28105/2048) (2241951/8388608) (28365167099/10000000000) (1873337113/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28105/2048) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28105/2048) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp121 rp122 h1 h2
  have hx2r : (1948090150961108847/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (1948090150961108847/204800000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (211595/65536) (212213/65536) hx2r (by norm_num)
  have hd2 := dtrig _ (3311/1024) (309/65536) (by norm_num) hx2
  have hc2r : (-1992442123/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953454859/10000000000) := cos_encl2 _ (3311/1024) (isub (-1992442123/2000000000) (-9953454859/10000000000) (imul_py (-9957888081/10000000000) (-9957777393/10000000000) pt234.1 hd2.1 (by norm_num)) (imul_nx (-2161267/5000000000) (2161267/5000000000) pt234.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-481859937/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-434903739/5000000000) := sin_encl2 _ (3311/1024) (iadd (-481859937/5000000000) (-434903739/5000000000) (imul_py (-229192193/2500000000) (-45837929/500000000) pt234.2 hd2.1 (by norm_num)) (imul_nx (-23475551/5000000000) (23475551/5000000000) pt234.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1992442123/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953454859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-481859937/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-434903739/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-7044348343/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6962339279/10000000000) := imul_px (-7044348343/10000000000) (-6962339279/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-681453019/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-304210691/5000000000) := imul_px (-681453019/10000000000) (-304210691/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (2955651657/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3037660721/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-681453019/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-304210691/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp124 rp125 h1 h2
  have hx3r : (3087649837299103769/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (3087649837299103769/204800000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2631557/1048576) (2647163/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5155/2048) (7803/1048576) (by norm_num) hx3
  have hc3r : (-2039012341/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2017201123/2500000000) := cos_encl2 _ (5155/2048) (isub (-2039012341/2500000000) (-2017201123/2500000000) (imul_py (-8112539239/10000000000) (-8112314617/10000000000) pt235.1 hd3.1 (by norm_num)) (imul_px (-348081/80000000) (348081/80000000) pt235.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5786408457/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5907309607/10000000000) := sin_encl2 _ (5155/2048) (iadd (5786408457/10000000000) (5907309607/10000000000) (imul_nn (2923389043/5000000000) (2923469989/5000000000) pt235.2 hd3.1 (by norm_num)) (imul_nx (-60369629/10000000000) (60369629/10000000000) pt235.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2039012341/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2017201123/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5786408457/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5907309607/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-470889867/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-572405041/1250000000) := imul_px (-470889867/1000000000) (-572405041/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (656785153/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3410587787/10000000000) := imul_nn (656785153/2000000000) (3410587787/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1753247013/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1541579607/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1301236373/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (560433281/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp127 rp128 h1 h2
  have hx4r : (3896180301924831459/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (3896180301924831459/204800000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (183249/1048576) (202799/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (377/2048) (9775/1048576) (by norm_num) hx4
  have hc4r : (4906778041/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924055309/5000000000) := cos_encl2 _ (377/2048) (isub (4906778041/5000000000) (4924055309/5000000000) (imul_nn (9830619763/10000000000) (9831046937/10000000000) pt236.1 hd4.1 (by norm_num)) (imul_px (-17063681/10000000000) (17063681/10000000000) pt236.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1738715321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (192208817/1000000000) := sin_encl2 _ (377/2048) (iadd (1738715321/10000000000) (192208817/1000000000) (imul_nn (1830361977/10000000000) (915220757/5000000000) pt236.2 hd4.1 (by norm_num)) (imul_px (-1431979/156250000) (1431979/156250000) pt236.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4906778041/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4924055309/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1738715321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (192208817/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (960326897/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4924056483/10000000000) := imul_nn (960326897/2000000000) (4924056483/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (425364433/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (192208863/2000000000) := imul_nn (425364433/5000000000) (192208863/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (190524217/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (845619219/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (863300403/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (23520067/62500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp130 rp131 h1 h2
  have hx5r : (9046650505786831707/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (9046650505786831707/409600000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3394137/1048576) (3416487/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6651/2048) (11175/1048576) (by norm_num) hx5
  have hc5r : (-9955180611/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-993207191/1000000000) := cos_encl2 _ (6651/2048) (isub (-9955180611/10000000000) (-993207191/1000000000) (imul_py (-4971954307/5000000000) (-9943343907/10000000000) pt237.1 hd5.1 (by norm_num)) (imul_nx (-11271997/10000000000) (11271997/10000000000) pt237.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1163652723/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-951642013/10000000000) := sin_encl2 _ (6651/2048) (iadd (-1163652723/10000000000) (-951642013/10000000000) (imul_py (-1057677401/10000000000) (-211523467/2000000000) pt237.2 hd5.1 (by norm_num)) (imul_nx (-52987661/5000000000) (52987661/5000000000) pt237.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9955180611/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-993207191/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1163652723/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-951642013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2226046921/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1082862507/2500000000) := imul_px (-2226046921/5000000000) (-1082862507/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-520401521/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-415018121/10000000000) := imul_px (-520401521/10000000000) (-415018121/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-140370637/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-29655411/312500000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2932800091/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3348192599/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp133 rp134 h1 h2
  have hx6r : (10071479976525647141/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (10071479976525647141/409600000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3008897/524288) (3021439/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (5889/1024) (6271/524288) (by norm_num) hx6
  have hc6r : (1711114557/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4338789141/5000000000) := cos_encl2 _ (5889/1024) (isub (1711114557/2000000000) (4338789141/5000000000) (imul_nn (8616267339/10000000000) (538555233/625000000) pt238.1 hd6.1 (by norm_num)) (imul_nx (-30347277/5000000000) (30347277/5000000000) pt238.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2588722337/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4970948883/10000000000) := sin_encl2 _ (5889/1024) (iadd (-2588722337/5000000000) (-4970948883/10000000000) (imul_py (-5074378271/10000000000) (-2537007643/5000000000) pt238.2 hd6.1 (by norm_num)) (imul_px (-103066403/10000000000) (103066403/10000000000) pt238.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1711114557/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4338789141/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2588722337/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4970948883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (84909193/250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3542607663/10000000000) := imul_nn (84909193/250000000) (3542607663/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-132105227/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-493338399/2500000000) := imul_px (-132105227/625000000) (-493338399/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (39853227/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2593634511/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (819116459/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1374839003/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp136 rp137 h1 h2
  have hx7r : (10937960947834664359/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (10937960947834664359/409600000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1647359/1048576) (1674497/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (811/512) (13569/1048576) (by norm_num) hx7
  have hc7r : (-10450779/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1236401/5000000000) := cos_encl2 _ (811/512) (isub (-10450779/400000000) (-1236401/5000000000) (imul_py (-6593833/500000000) (-131865617/10000000000) pt239.1 hd7.1 (by norm_num)) (imul_px (-25878563/2000000000) (25878563/2000000000) pt239.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9996586653/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (156263077/156250000) := sin_encl2 _ (811/512) (iadd (9996586653/10000000000) (156263077/156250000) (imul_nn (9998293191/10000000000) (999913039/1000000000) pt239.2 hd7.1 (by norm_num)) (imul_nx (-853269/5000000000) (853269/5000000000) pt239.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-10450779/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1236401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9996586653/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (156263077/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-98750617/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-906641/10000000000) := imul_px (-98750617/10000000000) (-906641/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3665201873/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (472495311/1250000000) := imul_nn (3665201873/10000000000) (472495311/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1893910733/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (259272787/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1121079583/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5154801491/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp139 rp140 h1 h2
  have hx8r : (11688540905777102521/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (11688540905777102521/409600000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (223067/65536) (224869/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (6999/2048) (901/65536) (by norm_num) hx8
  have hc8r : (-4829643769/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2395869459/2500000000) := cos_encl2 _ (6999/2048) (isub (-4829643769/5000000000) (-2395869459/2500000000) (imul_py (-9621837349/10000000000) (-384837121/400000000) pt240.1 hd8.1 (by norm_num)) (imul_nx (-37450189/10000000000) (37450189/10000000000) pt240.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1428147751/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2591472773/10000000000) := sin_encl2 _ (6999/2048) (iadd (-1428147751/5000000000) (-2591472773/10000000000) (imul_py (-340501607/1250000000) (-2723755419/10000000000) pt240.2 hd8.1 (by norm_num)) (imul_nx (-66141323/5000000000) (66141323/5000000000) pt240.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4829643769/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2395869459/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1428147751/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2591472773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3415075241/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1639974879/5000000000) := imul_px (-3415075241/10000000000) (-1639974879/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-126231671/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-177386553/2000000000) := imul_px (-126231671/1250000000) (-177386553/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-380291127/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-5368921/78125000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (868616241/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2133934363/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp142 rp143 h1 h2
  have hx9r : (3087649837300407841/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15453080452411901663/512000000000000000) := imul_nn (3087649837300407841/102400000000000000) (15453080452411901663/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2631971/524288) (2647261/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10311/2048) (7645/524288) (by norm_num) hx9
  have hc9r : (3028644079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (826399991/2500000000) := cos_encl2 _ (10311/2048) (isub (3028644079/10000000000) (826399991/2500000000) (imul_nn (3166953659/10000000000) (197955649/625000000) pt241.1 hd9.1 (by norm_num)) (imul_nx (-6915479/500000000) (6915479/500000000) pt241.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4765672509/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9437967791/10000000000) := sin_encl2 _ (10311/2048) (iadd (-4765672509/5000000000) (-9437967791/10000000000) (imul_py (-4742580301/5000000000) (-9484152207/10000000000) pt241.2 hd9.1 (by norm_num)) (imul_px (-1443263/312500000) (1443263/312500000) pt241.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3028644079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (826399991/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4765672509/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9437967791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (30483637/312500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1101867181/10000000000) := imul_nn (30483637/312500000) (1101867181/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3177116521/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-379976751/1250000000) := imul_px (-3177116521/10000000000) (-379976751/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (-136422031/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (414645293/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (297348443/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (614027359/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp145 rp146 h1 h2
  have hx10r : (1294283080771427131/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8097040479516699477/256000000000000000) := imul_nn (1294283080771427131/40960000000000000) (8097040479516699477/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (191221/1048576) (223499/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (405/2048) (16139/1048576) (by norm_num) hx10
  have hc10r : (4886851483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1967068471/2000000000) := cos_encl2 _ (405/2048) (isub (4886851483/5000000000) (1967068471/2000000000) (imul_nn (612746373/625000000) (9805103353/10000000000) pt242.1 hd10.1 (by norm_num)) (imul_px (-15119501/5000000000) (15119501/5000000000) pt242.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (906764307/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2115588877/10000000000) := sin_encl2 _ (405/2048) (iadd (906764307/5000000000) (2115588877/10000000000) (imul_nn (196444239/1000000000) (1964675101/10000000000) pt242.2 hd10.1 (by norm_num)) (imul_px (-9432111/625000000) (9432111/625000000) pt242.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4886851483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1967068471/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (906764307/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2115588877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2981493873/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1555104893/5000000000) := imul_nn (2981493873/10000000000) (1555104893/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (553221687/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (5226627/78125000) := imul_nn (553221687/10000000000) (5226627/78125000) hp10 hs10 (by norm_num)
  have hS10 : (2435805749/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3524855079/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (85057013/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (948531487/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp148 rp149 h1 h2
  have hx11r : (6739284664197188257/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16864397453597216679/512000000000000000) := imul_nn (6739284664197188257/204800000000000000) (16864397453597216679/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1562733/1048576) (1596307/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3085/2048) (16787/1048576) (by norm_num) hx11
  have hc11r : (96839433/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (401900789/5000000000) := cos_encl2 _ (3085/2048) (isub (96839433/2000000000) (401900789/5000000000) (imul_nn (80494763/1250000000) (644040639/10000000000) pt243.1 hd11.1 (by norm_num)) (imul_px (-159760939/10000000000) (159760939/10000000000) pt243.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4983824769/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497387423/2500000000) := sin_encl2 _ (3085/2048) (iadd (4983824769/5000000000) (2497387423/2500000000) (imul_nn (4988980099/5000000000) (1247404879/1250000000) pt243.2 hd11.1 (by norm_num)) (imul_px (-515533/500000000) (515533/500000000) pt243.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (96839433/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (401900789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4983824769/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2497387423/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (35155553/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (242355393/10000000000) := imul_nn (35155553/2500000000) (242355393/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (578967839/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1505981889/5000000000) := imul_nn (578967839/2000000000) (1505981889/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2576427961/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (470901309/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (149816373/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (76703543/156250000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp151 rp152 h1 h2
  have hx12r : (13967660278453081123/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17476348467965284469/512000000000000000) := imul_nn (13967660278453081123/409600000000000000) (17476348467965284469/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1407593/524288) (1424791/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1383/512) (8599/524288) (by norm_num) hx12
  have hc12r : (-364625823/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8974584903/10000000000) := cos_encl2 _ (1383/512) (isub (-364625823/400000000) (-8974584903/10000000000) (imul_py (-904572357/1000000000) (-2261126727/2500000000) pt244.1 hd12.1 (by norm_num)) (imul_px (-13984401/2000000000) (13984401/2000000000) pt244.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1028566581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4411562819/10000000000) := sin_encl2 _ (1383/512) (iadd (1028566581/2500000000) (4411562819/10000000000) (imul_nn (1065656967/2500000000) (170528051/400000000) pt244.2 hd12.1 (by norm_num)) (imul_nx (-18545193/1250000000) (18545193/1250000000) pt244.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-364625823/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8974584903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1028566581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4411562819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2631461797/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2492075927/10000000000) := imul_px (-2631461797/10000000000) (-2492075927/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (7140347/62500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1273509257/10000000000) := imul_nn (7140347/62500000) (1273509257/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-13758459/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (255026909/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (977572969/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6182536009/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp154 rp155 h1 h2
  have hx13r : (14417580338286026979/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1803928883103327019/51200000000000000) := imul_nn (14417580338286026979/409600000000000000) (1803928883103327019/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3967015/1048576) (4002777/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7783/2048) (17881/1048576) (by norm_num) hx13
  have hc13r : (-8012261727/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7802356949/10000000000) := cos_encl2 _ (7783/2048) (isub (-8012261727/10000000000) (-7802356949/10000000000) (imul_py (-1976971057/2500000000) (-494170903/625000000) pt245.1 hd13.1 (by norm_num)) (imul_nx (-104377499/10000000000) (104377499/10000000000) pt245.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3127873161/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-748144449/1250000000) := sin_encl2 _ (7783/2048) (iadd (-3127873161/5000000000) (-748144449/1250000000) (imul_py (-95638999/156250000) (-3060002989/5000000000) pt245.2 hd13.1 (by norm_num)) (imul_nx (-67425193/5000000000) (67425193/5000000000) pt245.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8012261727/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7802356949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3127873161/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-748144449/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2222202769/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1039485699/5000000000) := imul_px (-2222202769/10000000000) (-1039485699/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1735032787/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-19934629/125000000) := imul_px (-1735032787/10000000000) (-19934629/125000000) hp13 hs13 (by norm_num)
  have hS13 : (-455447321/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-803836853/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1576416029/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4587765689/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp168 rp169 h1 h2
  have hx14r : (185426765622026159/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2320061274898799627/64000000000000000) := imul_nn (185426765622026159/5120000000000000) (2320061274898799627/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5033411/1048576) (5070397/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (9867/2048) (18493/1048576) (by norm_num) hx14
  have hc14r : (877319653/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (12282489/100000000) := cos_encl2 _ (9867/2048) (isub (877319653/10000000000) (12282489/100000000) (imul_nn (210540481/2000000000) (263216537/2500000000) pt246.1 hd14.1 (by norm_num)) (imul_nx (-5480711/312500000) (5480711/312500000) pt246.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4981493923/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9924303967/10000000000) := sin_encl2 _ (9867/2048) (iadd (-4981493923/5000000000) (-9924303967/10000000000) (imul_py (-9944419183/10000000000) (-994287263/1000000000) pt246.2 hd14.1 (by norm_num)) (imul_px (-18568663/10000000000) (18568663/10000000000) pt246.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (877319653/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (12282489/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4981493923/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9924303967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (112500743/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (20516469/625000000) := imul_nn (112500743/5000000000) (20516469/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-133136097/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-636308311/2500000000) := imul_px (-133136097/500000000) (-636308311/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-2052235119/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-475573349/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (245055059/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (408506489/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp248 rp249 h1 h2
  have hx15r : (15221950180390244291/409600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74397332282648947/2000000000000000) := imul_nn (15221950180390244291/409600000000000000) (74397332282648947/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6025695/1048576) (6063649/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (5903/1024) (18977/1048576) (by norm_num) hx15
  have hc15r : (4297167627/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4387573689/5000000000) := cos_encl2 _ (5903/1024) (isub (4297167627/5000000000) (4387573689/5000000000) (imul_nn (4342015061/5000000000) (868545251/1000000000) pt247.1 hd15.1 (by norm_num)) (imul_nx (-22423717/2500000000) (22423717/2500000000) pt247.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1022657399/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2399049419/5000000000) := sin_encl2 _ (5903/1024) (iadd (-1022657399/2000000000) (-2399049419/5000000000) (imul_py (-4956098739/10000000000) (-2477643547/5000000000) pt247.2 hd15.1 (by norm_num)) (imul_px (-4912133/312500000) (4912133/312500000) pt247.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4297167627/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4387573689/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1022657399/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2399049419/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (212711029/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (453146919/2000000000) := imul_nn (212711029/1000000000) (453146919/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-660122887/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1187536337/10000000000) := imul_px (-660122887/5000000000) (-1187536337/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (74875171/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (895080623/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-103766957/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (213749027/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-895080623/10000000000) (-1813383/500000000) hM hS15 (by norm_num)
  have e2 := imul_px (-142537697/125000000) (5872253543/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (638133087/200000000) (1359440757/400000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (19608557967/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (45694258351/10000000000) := iadd (19608557967/10000000000) (45694258351/10000000000) (iadd (-12298096383/10000000000) (5854119713/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1027522793/10000000000) (768445071/312500000) hT hS15 (by norm_num)
  have f2 := imul_nx (-213749027/5000000000) (103766957/2500000000) hM hI15 (by norm_num)
  have f3 := icmul (-1980368661/1000000000) (-3562609011/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (921275001/500000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (5602678367/1250000000) := isub (921275001/500000000) (5602678367/1250000000) (isub (122490993/2000000000) (12508870163/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-566433649/5000000000) (-515159523/5000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-9067664579/5000000000) (-4074183197/2500000000) hT hi15 (by norm_num)
  have hY := iadd (-2408524557/1250000000) (-8663525917/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (29190641943/10000000000) (15561436921/5000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (575212913/10000000000) (660122887/10000000000) hM hi15 (by norm_num)
  have hYI := isub (1783157441/625000000) (30547660929/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1889445228577/10000000000) (-377133766651/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (214630127/500000000) hT h2s (by norm_num)
  have g1 := imul_py (-17123925679/400000000) (-200551278937/5000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-566729037/10000000000) (0) hwi hi15 (by norm_num)
  have hZ := iadd (-107166217753/2500000000) (-200551278937/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (60786863/625000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (223930025903/10000000000) (15590825489/625000000) hw hi15 (by norm_num)
  have hZI := isub (-15590825489/625000000) (-44591487219/2000000000) g3 g4 (by norm_num)
  have hPR2 : (12945306189/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (13275002259/2500000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2207273/12500000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (14658757493/5000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12945306189/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2207273/12500000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (1/2) (33/64) (7033/512) (4331861/16777216) (12945306189/5000000000) (2207273/12500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

end RB2_H_c14
end EM

#print axioms EM.RB2_H_c14.tile0
#print axioms EM.RB2_H_c14.tile1
#print axioms EM.RB2_H_c14.tile2
#print axioms EM.RB2_H_c14.tile3
#print axioms EM.RB2_H_c14.tile4
#print axioms EM.RB2_H_c14.tile5
#print axioms EM.RB2_H_c14.tile6
#print axioms EM.RB2_H_c14.tile7
#print axioms EM.RB2_H_c14.tile8
#print axioms EM.RB2_H_c14.tile9
