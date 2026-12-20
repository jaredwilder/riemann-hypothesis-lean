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
namespace RB2_H_c15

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

theorem pt0 : ((-4982780453/5000000000) ≤ Real.cos (1651/512) ∧ Real.cos (1651/512) ≤ (-1993112181/2000000000)) ∧ ((-829213989/10000000000) ≤ Real.sin (1651/512) ∧ Real.sin (1651/512) ≤ (-207303497/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-8028935113/10000000000) ≤ Real.cos (2563/1024) ∧ Real.cos (2563/1024) ≤ (-1003616889/1250000000)) ∧ ((2980612393/5000000000) ≤ Real.sin (2563/1024) ∧ Real.sin (2563/1024) ≤ (5961224787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9863316007/10000000000) ≤ Real.cos (339/2048) ∧ Real.cos (339/2048) ≤ (1232914501/1250000000)) ∧ ((51491403/312500000) ≤ Real.sin (339/2048) ∧ Real.sin (339/2048) ≤ (1647724897/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9963922341/10000000000) ≤ Real.cos (413/128) ∧ Real.cos (413/128) ≤ (-498196117/500000000)) ∧ ((-848676381/10000000000) ≤ Real.sin (413/128) ∧ Real.sin (413/128) ≤ (-42433819/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((13588833/16000000) ≤ Real.cos (11729/2048) ∧ Real.cos (11729/2048) ≤ (4246510313/5000000000)) ∧ ((-105581439/200000000) ≤ Real.sin (11729/2048) ∧ Real.sin (11729/2048) ≤ (-5279071949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((122022739/10000000000) ≤ Real.cos (399/256) ∧ Real.cos (399/256) ≤ (6101137/500000000)) ∧ ((4999627747/5000000000) ≤ Real.sin (399/256) ∧ Real.sin (399/256) ≤ (1999851099/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-2423178997/2500000000) ≤ Real.cos (6943/2048) ∧ Real.cos (6943/2048) ≤ (-9692715987/10000000000)) ∧ ((-1229965121/5000000000) ≤ Real.sin (6943/2048) ∧ Real.sin (6943/2048) ≤ (-2459930241/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((722021353/2500000000) ≤ Real.cos (10251/2048) ∧ Real.cos (10251/2048) ≤ (2888085413/10000000000)) ∧ ((-478693437/500000000) ≤ Real.sin (10251/2048) ∧ Real.sin (10251/2048) ≤ (-9573868739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 34 64 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 33 64 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1232509873/1250000000) ≤ Real.cos (343/2048) ∧ Real.cos (343/2048) ≤ (1972015797/2000000000)) ∧ ((166698603/1000000000) ≤ Real.sin (343/2048) ∧ Real.sin (343/2048) ≤ (1666986031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 34 64 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 33 64 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((191105331/2000000000) ≤ Real.cos (3021/2048) ∧ Real.cos (3021/2048) ≤ (1866263/19531250)) ∧ ((4977121879/5000000000) ≤ Real.sin (3021/2048) ∧ Real.sin (3021/2048) ≤ (9954243759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 34 64 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 33 64 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-139084973/156250000) ≤ Real.cos (5465/2048) ∧ Real.cos (5465/2048) ≤ (-8901438271/10000000000)) ∧ ((2278398379/5000000000) ≤ Real.sin (5465/2048) ∧ Real.sin (5465/2048) ≤ (4556796759/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 34 64 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 33 64 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-4056217529/5000000000) ≤ Real.cos (7713/2048) ∧ Real.cos (7713/2048) ≤ (-8112435057/10000000000)) ∧ ((-233883381/400000000) ≤ Real.sin (7713/2048) ∧ Real.sin (7713/2048) ≤ (-1461771131/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 34 64 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 33 64 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((702679089/10000000000) ≤ Real.cos (9795/2048) ∧ Real.cos (9795/2048) ≤ (70267909/1000000000)) ∧ ((-1995056311/2000000000) ≤ Real.sin (9795/2048) ∧ Real.sin (9795/2048) ≤ (-4987640777/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 34 64 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 33 64 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9957888081/10000000000) ≤ Real.cos (3311/1024) ∧ Real.cos (3311/1024) ≤ (-124473601/125000000)) ∧ ((-229192193/2500000000) ≤ Real.sin (3311/1024) ∧ Real.sin (3311/1024) ≤ (-916768771/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-8112539239/10000000000) ≤ Real.cos (5155/2048) ∧ Real.cos (5155/2048) ≤ (-4056269619/5000000000)) ∧ ((5846939977/10000000000) ≤ Real.sin (5155/2048) ∧ Real.sin (5155/2048) ≤ (2923469989/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt41 : ((1228880867/1250000000) ≤ Real.cos (377/2048) ∧ Real.cos (377/2048) ≤ (9831046937/10000000000)) ∧ ((1830441513/10000000000) ≤ Real.sin (377/2048) ∧ Real.sin (377/2048) ≤ (915220757/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt42 : ((-4971954307/5000000000) ≤ Real.cos (6651/2048) ∧ Real.cos (6651/2048) ≤ (-9943908613/10000000000)) ∧ ((-1057677401/10000000000) ≤ Real.sin (6651/2048) ∧ Real.sin (6651/2048) ≤ (-5288387/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((8616883727/10000000000) ≤ Real.cos (5889/1024) ∧ Real.cos (5889/1024) ≤ (538555233/625000000)) ∧ ((-5074378271/10000000000) ≤ Real.sin (5889/1024) ∧ Real.sin (5889/1024) ≤ (-507437827/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((-6593833/500000000) ≤ Real.cos (811/512) ∧ Real.cos (811/512) ≤ (-131876659/10000000000)) ∧ ((9999130389/10000000000) ≤ Real.sin (811/512) ∧ Real.sin (811/512) ≤ (999913039/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-9621837349/10000000000) ≤ Real.cos (6999/2048) ∧ Real.cos (6999/2048) ≤ (-2405459337/2500000000)) ∧ ((-340501607/1250000000) ≤ Real.sin (6999/2048) ∧ Real.sin (6999/2048) ≤ (-544802571/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((3167290383/10000000000) ≤ Real.cos (10311/2048) ∧ Real.cos (10311/2048) ≤ (197955649/625000000)) ∧ ((-4742580301/5000000000) ≤ Real.sin (10311/2048) ∧ Real.sin (10311/2048) ≤ (-9485160601/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((1225637919/1250000000) ≤ Real.cos (405/2048) ∧ Real.cos (405/2048) ≤ (9805103353/10000000000)) ∧ ((19646751/100000000) ≤ Real.sin (405/2048) ∧ Real.sin (405/2048) ≤ (1964675101/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((322020319/5000000000) ≤ Real.cos (3085/2048) ∧ Real.cos (3085/2048) ≤ (644040639/10000000000)) ∧ ((9979239031/10000000000) ≤ Real.sin (3085/2048) ∧ Real.sin (3085/2048) ≤ (1247404879/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-904572357/1000000000) ≤ Real.cos (1383/512) ∧ Real.cos (1383/512) ≤ (-9045723569/10000000000)) ∧ ((2131600637/5000000000) ≤ Real.sin (1383/512) ∧ Real.sin (1383/512) ≤ (170528051/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-1976971057/2500000000) ≤ Real.cos (7783/2048) ∧ Real.cos (7783/2048) ≤ (-7907884227/10000000000)) ∧ ((-95638999/156250000) ≤ Real.sin (7783/2048) ∧ Real.sin (7783/2048) ≤ (-1224179187/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((1052866147/10000000000) ≤ Real.cos (9867/2048) ∧ Real.cos (9867/2048) ≤ (263216537/2500000000)) ∧ ((-9944419183/10000000000) ≤ Real.sin (9867/2048) ∧ Real.sin (9867/2048) ≤ (-4972209591/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-1995193219/2000000000) ≤ Real.cos (411/128) ∧ Real.cos (411/128) ≤ (-4987983047/5000000000)) ∧ ((-692892833/10000000000) ≤ Real.sin (411/128) ∧ Real.sin (411/128) ≤ (-21652901/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp53 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt55 : ((-1974005903/2500000000) ≤ Real.cos (5081/2048) ∧ Real.cos (5081/2048) ≤ (-7896023611/10000000000)) ∧ ((6136188647/10000000000) ≤ Real.sin (5081/2048) ∧ Real.sin (5081/2048) ≤ (767023581/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp56 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((1980935659/2000000000) ≤ Real.cos (283/2048) ∧ Real.cos (283/2048) ≤ (1238084787/1250000000)) ∧ ((1377442509/10000000000) ≤ Real.sin (283/2048) ∧ Real.sin (283/2048) ≤ (137744251/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt61 : ((-1997218791/2000000000) ≤ Real.cos (3271/1024) ∧ Real.cos (3271/1024) ≤ (-4993046977/5000000000)) ∧ ((-527188333/10000000000) ≤ Real.sin (3271/1024) ∧ Real.sin (3271/1024) ≤ (-131797083/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp62 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt64 : ((32430541/39062500) ≤ Real.cos (11657/2048) ∧ Real.cos (11657/2048) ≤ (8302218497/10000000000)) ∧ ((-2787165587/5000000000) ≤ Real.sin (11657/2048) ∧ Real.sin (11657/2048) ≤ (-5574331173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 35 64 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 34 64 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((126887447/2500000000) ≤ Real.cos (3113/2048) ∧ Real.cos (3113/2048) ≤ (507549789/10000000000)) ∧ ((4993555677/5000000000) ≤ Real.sin (3113/2048) ∧ Real.sin (3113/2048) ≤ (1997422271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 35 64 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 34 64 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((-4892715741/5000000000) ≤ Real.cos (6859/2048) ∧ Real.cos (6859/2048) ≤ (-9785431481/10000000000)) ∧ ((-2060420037/10000000000) ≤ Real.sin (6859/2048) ∧ Real.sin (6859/2048) ≤ (-515105009/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 35 64 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 34 64 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((98777511/400000000) ≤ Real.cos (5081/1024) ∧ Real.cos (5081/1024) ≤ (154339861/625000000)) ∧ ((-9690298091/10000000000) ≤ Real.sin (5081/1024) ∧ Real.sin (5081/1024) ≤ (-969029809/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 35 64 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 34 64 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((4962793333/5000000000) ≤ Real.cos (125/1024) ∧ Real.cos (125/1024) ≤ (9925586667/10000000000)) ∧ ((1217673733/10000000000) ≤ Real.sin (125/1024) ∧ Real.sin (125/1024) ≤ (608836867/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 35 64 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 34 64 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt79 : ((712872247/5000000000) ≤ Real.cos (731/512) ∧ Real.cos (731/512) ≤ (285148899/2000000000)) ∧ ((4948920403/5000000000) ≤ Real.sin (731/512) ∧ Real.sin (731/512) ≤ (9897840807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 35 64 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 34 64 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt82 : ((-4332991039/5000000000) ≤ Real.cos (1341/512) ∧ Real.cos (1341/512) ≤ (-8665982077/10000000000)) ∧ ((2495032797/5000000000) ≤ Real.sin (1341/512) ∧ Real.sin (1341/512) ≤ (998013119/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp83 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 35 64 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 34 64 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((-8396120781/10000000000) ≤ Real.cos (3805/1024) ∧ Real.cos (3805/1024) ≤ (-419806039/500000000)) ∧ ((-5431864859/10000000000) ≤ Real.sin (3805/1024) ∧ Real.sin (3805/1024) ≤ (-2715932429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 35 64 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 34 64 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((90393923/5000000000) ≤ Real.cos (1211/256) ∧ Real.cos (1211/256) ≤ (180787847/10000000000)) ∧ ((-1999673131/2000000000) ≤ Real.sin (1211/256) ∧ Real.sin (1211/256) ≤ (-4999182827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 35 64 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 34 64 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((1642264771/2000000000) ≤ Real.cos (1453/256) ∧ Real.cos (1453/256) ≤ (513207741/625000000)) ∧ ((-5707377729/10000000000) ≤ Real.sin (1453/256) ∧ Real.sin (1453/256) ≤ (-89177777/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 35 64 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 34 64 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((4810265213/5000000000) ≤ Real.cos (283/1024) ∧ Real.cos (283/1024) ≤ (9620530427/10000000000)) ∧ ((341078123/1250000000) ≤ Real.sin (283/1024) ∧ Real.sin (283/1024) ≤ (545724997/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 35 64 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 34 64 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 36 64 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 35 64 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 36 64 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 35 64 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 36 64 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 35 64 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 36 64 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 35 64 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 36 64 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 35 64 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 36 64 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 35 64 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 36 64 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 35 64 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-4974477247/5000000000) ≤ Real.cos (6641/2048) ∧ Real.cos (6641/2048) ≤ (-9948954493/10000000000)) ∧ ((-201822149/2000000000) ≤ Real.sin (6641/2048) ∧ Real.sin (6641/2048) ≤ (-126138843/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-4098657173/5000000000) ≤ Real.cos (5185/2048) ∧ Real.cos (5185/2048) ≤ (-1639462869/2000000000)) ∧ ((2863740453/5000000000) ≤ Real.sin (5185/2048) ∧ Real.sin (5185/2048) ≤ (5727480907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((2449093719/2500000000) ≤ Real.cos (207/1024) ∧ Real.cos (207/1024) ≤ (9796374877/10000000000)) ∧ ((250968103/1250000000) ≤ Real.sin (207/1024) ∧ Real.sin (207/1024) ≤ (80309793/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-4959445983/5000000000) ≤ Real.cos (6695/2048) ∧ Real.cos (6695/2048) ≤ (-1983778393/2000000000)) ∧ ((-1271055537/10000000000) ≤ Real.sin (6695/2048) ∧ Real.sin (6695/2048) ≤ (-79440971/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((873343699/1000000000) ≤ Real.cos (5913/1024) ∧ Real.cos (5913/1024) ≤ (8733436991/10000000000)) ∧ ((-1217761223/2500000000) ≤ Real.sin (5913/1024) ∧ Real.sin (5913/1024) ≤ (-4871044891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-195285089/5000000000) ≤ Real.cos (3297/2048) ∧ Real.cos (3297/2048) ≤ (-390570177/10000000000)) ∧ ((1998473967/2000000000) ≤ Real.sin (3297/2048) ∧ Real.sin (3297/2048) ≤ (2498092459/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-9543765097/10000000000) ≤ Real.cos (7055/2048) ∧ Real.cos (7055/2048) ≤ (-1192970637/1250000000)) ∧ ((-373257363/1250000000) ≤ Real.sin (7055/2048) ∧ Real.sin (7055/2048) ≤ (-2986058903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 33 64 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 32 64 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((1719596247/5000000000) ≤ Real.cos (5185/1024) ∧ Real.cos (5185/1024) ≤ (687838499/2000000000)) ∧ ((-9389992279/10000000000) ≤ Real.sin (5185/1024) ∧ Real.sin (5185/1024) ≤ (-4694996139/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 33 64 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 32 64 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((9740037263/10000000000) ≤ Real.cos (117/512) ∧ Real.cos (117/512) ≤ (608752329/625000000)) ∧ ((566329967/2500000000) ≤ Real.sin (117/512) ∧ Real.sin (117/512) ≤ (2265319869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 33 64 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 32 64 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((81761391/2500000000) ≤ Real.cos (1575/1024) ∧ Real.cos (1575/1024) ≤ (65409113/2000000000)) ∧ ((9994650629/10000000000) ≤ Real.sin (1575/1024) ∧ Real.sin (1575/1024) ≤ (999465063/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 33 64 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 32 64 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-4590164223/5000000000) ≤ Real.cos (5599/2048) ∧ Real.cos (5599/2048) ≤ (-1836065689/2000000000)) ∧ ((198252173/500000000) ≤ Real.sin (5599/2048) ∧ Real.sin (5599/2048) ≤ (3965043461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 33 64 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 32 64 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((-769721391/1000000000) ≤ Real.cos (1963/512) ∧ Real.cos (1963/512) ≤ (-7697213909/10000000000)) ∧ ((-1276759931/2000000000) ≤ Real.sin (1963/512) ∧ Real.sin (1963/512) ≤ (-3191899827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 33 64 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 32 64 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((1396917267/10000000000) ≤ Real.cos (4969/1024) ∧ Real.cos (4969/1024) ≤ (349229317/2500000000)) ∧ ((-4950975211/5000000000) ≤ Real.sin (4969/1024) ∧ Real.sin (4969/1024) ≤ (-9901950421/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 33 64 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 32 64 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((8858822171/10000000000) ≤ Real.cos (1485/256) ∧ Real.cos (1485/256) ≤ (2214705543/2500000000)) ∧ ((-289943891/625000000) ≤ Real.sin (1485/256) ∧ Real.sin (1485/256) ≤ (-927820451/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 33 64 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 32 64 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((9193792143/10000000000) ≤ Real.cos (207/512) ∧ Real.cos (207/512) ≤ (574612009/625000000)) ∧ ((3933724191/10000000000) ≤ Real.sin (207/512) ∧ Real.sin (207/512) ≤ (122928881/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 33 64 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 32 64 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((-1987832923/2000000000) ≤ Real.cos (1665/512) ∧ Real.cos (1665/512) ≤ (-4969582307/5000000000)) ∧ ((-220273173/2000000000) ≤ Real.sin (1665/512) ∧ Real.sin (1665/512) ≤ (-137670733/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((-828033053/1000000000) ≤ Real.cos (5215/2048) ∧ Real.cos (5215/2048) ≤ (-8280330529/10000000000)) ∧ ((700849109/1250000000) ≤ Real.sin (5215/2048) ∧ Real.sin (5215/2048) ≤ (5606792873/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((1951701083/2000000000) ≤ Real.cos (451/2048) ∧ Real.cos (451/2048) ≤ (1219813177/1250000000)) ∧ ((436878567/2000000000) ≤ Real.sin (451/2048) ∧ Real.sin (451/2048) ≤ (546098209/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((-1236252563/1250000000) ≤ Real.cos (3369/1024) ∧ Real.cos (3369/1024) ≤ (-9890020503/10000000000)) ∧ ((-1479018069/10000000000) ≤ Real.sin (3369/1024) ∧ Real.sin (3369/1024) ≤ (-369754517/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt172 : ((2211298263/2500000000) ≤ Real.cos (5937/1024) ∧ Real.cos (5937/1024) ≤ (8845193053/10000000000)) ∧ ((-4665035891/10000000000) ≤ Real.sin (5937/1024) ∧ Real.sin (5937/1024) ≤ (-466503589/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt173 : ((-644129543/10000000000) ≤ Real.cos (3349/2048) ∧ Real.cos (3349/2048) ≤ (-322064771/5000000000)) ∧ ((9979233293/10000000000) ≤ Real.sin (3349/2048) ∧ Real.sin (3349/2048) ≤ (4989616647/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((-4729278801/5000000000) ≤ Real.cos (7111/2048) ∧ Real.cos (7111/2048) ≤ (-9458557601/10000000000)) ∧ ((-3245872473/10000000000) ≤ Real.sin (7111/2048) ∧ Real.sin (7111/2048) ≤ (-405734059/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((231765031/625000000) ≤ Real.cos (10429/2048) ∧ Real.cos (10429/2048) ≤ (3708240497/10000000000)) ∧ ((-9287031411/10000000000) ≤ Real.sin (10429/2048) ∧ Real.sin (10429/2048) ≤ (-928703141/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((9667005779/10000000000) ≤ Real.cos (265/1024) ∧ Real.cos (265/1024) ≤ (483350289/500000000)) ∧ ((1279550629/5000000000) ≤ Real.sin (265/1024) ∧ Real.sin (265/1024) ≤ (2559101259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((4860539/5000000000) ≤ Real.cos (3215/2048) ∧ Real.cos (3215/2048) ≤ (9721079/10000000000)) ∧ ((399999811/400000000) ≤ Real.sin (3215/2048) ∧ Real.sin (3215/2048) ≤ (2499998819/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt178 : ((-186102177/200000000) ≤ Real.cos (2833/1024) ∧ Real.cos (2833/1024) ≤ (-9305108849/10000000000)) ∧ ((457830299/1250000000) ≤ Real.sin (2833/1024) ∧ Real.sin (2833/1024) ≤ (3662642393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt179 : ((-1869451807/2500000000) ≤ Real.cos (7921/2048) ∧ Real.cos (7921/2048) ≤ (-7477807227/10000000000)) ∧ ((-331972887/500000000) ≤ Real.sin (7921/2048) ∧ Real.sin (7921/2048) ≤ (-6639457739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt180 : ((347857929/2000000000) ≤ Real.cos (10009/2048) ∧ Real.cos (10009/2048) ≤ (869644823/5000000000)) ∧ ((-1969516403/2000000000) ≤ Real.sin (10009/2048) ∧ Real.sin (10009/2048) ≤ (-4923791007/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt181 : ((9018518667/10000000000) ≤ Real.cos (11953/2048) ∧ Real.cos (11953/2048) ≤ (2254629667/2500000000)) ∧ ((-4320453801/10000000000) ≤ Real.sin (11953/2048) ∧ Real.sin (11953/2048) ≤ (-21602269/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt182 : ((9043602829/10000000000) ≤ Real.cos (903/2048) ∧ Real.cos (903/2048) ≤ (904360283/1000000000)) ∧ ((266731137/625000000) ≤ Real.sin (903/2048) ∧ Real.sin (903/2048) ≤ (4267698193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt183 : ((2915950987/10000000000) ≤ Real.cos (2611/2048) ∧ Real.cos (2611/2048) ≤ (728987747/2500000000)) ∧ ((1913083687/2000000000) ≤ Real.sin (2611/2048) ∧ Real.sin (2611/2048) ≤ (2391354609/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 33 64 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 32 64 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (14039/1024) ≤ t) (h4 : t ≤ (28105/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14039/1024) ≤ t ∧ t ≤ (28105/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4865546633933998773/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1948090150966223957/204800000000000000) := imul_nn (4865546633933998773/512000000000000000) (1948090150966223957/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3376241/1048576) (3386255/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1651/512) (5007/1048576) (by norm_num) hx2
  have hc2r : (-9969520443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992297551/2000000000) := cos_encl2 _ (1651/512) (isub (-9969520443/10000000000) (-1992297551/2000000000) (imul_py (-4982780453/5000000000) (-2491361823/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3959537/10000000000) (3959537/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-438400007/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-781618509/10000000000) := sin_encl2 _ (1651/512) (iadd (-438400007/5000000000) (-781618509/10000000000) (imul_py (-829213989/10000000000) (-414602267/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-1903441/400000000) (1903441/400000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9969520443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1992297551/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-438400007/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-781618509/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3486789981/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3446449591/5000000000) := imul_px (-3486789981/5000000000) (-3446449591/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-153328213/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4225349/78125000) := imul_px (-153328213/2500000000) (-4225349/78125000) hp2 hs2 (by norm_num)
  have hS2 : (1513210019/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1553550409/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-153328213/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4225349/78125000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7711708960299255971/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6175299674608443379/409600000000000000) := imul_nn (7711708960299255971/512000000000000000) (6175299674608443379/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2616783/1048576) (2632241/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2563/1024) (7729/1048576) (by norm_num) hx3
  have hc3r : (-2018218749/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7984777119/10000000000) := cos_encl2 _ (2563/1024) (isub (-2018218749/2500000000) (-7984777119/10000000000) (imul_py (-8028935113/10000000000) (-4014358501/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-43939883/10000000000) (43939883/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (737735247/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6020405657/10000000000) := sin_encl2 _ (2563/1024) (iadd (737735247/1250000000) (6020405657/10000000000) (imul_nn (2980531423/5000000000) (5961224787/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-5918087/1000000000) (5918087/1000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2018218749/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7984777119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (737735247/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6020405657/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1145388211/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4454428827/10000000000) := imul_px (-1145388211/2500000000) (-4454428827/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3292454231/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3416726591/10000000000) := imul_nn (3292454231/10000000000) (3416726591/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-777566403/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1347328009/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2679141379/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2875881919/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9731093267874525681/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (389618030192995219/20480000000000000) := imul_nn (9731093267874525681/512000000000000000) (389618030192995219/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (20485/131072) (22907/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (339/2048) (1211/131072) (by norm_num) hx4
  have hc4r : (2461917843/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9878539663/10000000000) := cos_encl2 _ (339/2048) (isub (2461917843/2500000000) (9878539663/10000000000) (imul_nn (9862895027/10000000000) (1232914501/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3044731/2000000000) (3044731/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (31130509/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (347770803/2000000000) := sin_encl2 _ (339/2048) (iadd (31130509/200000000) (347770803/2000000000) (imul_nn (205956821/1250000000) (1647724897/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-45564559/5000000000) (45564559/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2461917843/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9878539663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (31130509/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (347770803/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2357539857/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4833432979/10000000000) := imul_nn (2357539857/5000000000) (4833432979/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (372633351/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (850797247/10000000000) := imul_nn (372633351/5000000000) (850797247/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (789986727/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (348610497/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3424408081/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1863339583/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22594898852649231513/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (904665050579707879/40960000000000000) := imul_nn (22594898852649231513/1024000000000000000) (904665050579707879/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1685991/524288) (1697305/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (413/128) (5657/524288) (by norm_num) hx5
  have hc5r : (-199461589/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1244273153/1250000000) := cos_encl2 _ (413/128) (isub (-199461589/200000000) (-1244273153/1250000000) (imul_py (-9963922341/10000000000) (-9963342333/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-9157109/10000000000) (9157109/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-47809291/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370558769/5000000000) := sin_encl2 _ (413/128) (iadd (-47809291/500000000) (-370558769/5000000000) (imul_py (-848676381/10000000000) (-848626977/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-107509439/10000000000) (107509439/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-199461589/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1244273153/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-47809291/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-370558769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4349336693/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4233287163/10000000000) := imul_px (-4349336693/10000000000) (-4233287163/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-83399999/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-315180327/10000000000) := imul_px (-83399999/2000000000) (-315180327/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-237877957/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-747182193/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1503704043/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3411498839/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25154511188479551719/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2014295995307179969/81920000000000000) := imul_nn (25154511188479551719/1024000000000000000) (2014295995307179969/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5992695/1048576) (6017801/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11729/2048) (12553/1048576) (by norm_num) hx6
  have hc6r : (26341293/31250000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8556218897/10000000000) := cos_encl2 _ (11729/2048) (isub (26341293/31250000) (8556218897/10000000000) (imul_nn (8492412031/10000000000) (4246510313/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-63198271/10000000000) (63198271/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1345186481/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2588509843/5000000000) := sin_encl2 _ (11729/2048) (iadd (-1345186481/2500000000) (-2588509843/5000000000) (imul_py (-105581439/200000000) (-263934683/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-50836987/5000000000) (50836987/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (26341293/31250000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8556218897/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1345186481/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2588509843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1626912017/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3396626763/10000000000) := imul_nn (1626912017/5000000000) (3396626763/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2136035301/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1998420203/10000000000) := imul_px (-2136035301/10000000000) (-1998420203/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2064434249/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (264944457/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (174274557/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (353269659/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27318632582574426781/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2734490236961230671/102400000000000000) := imul_nn (27318632582574426781/1024000000000000000) (2734490236961230671/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1620687/1048576) (1647921/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (399/256) (13617/1048576) (by norm_num) hx7
  have hc7r : (-1567943/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (31484363/1250000000) := cos_encl2 _ (399/256) (isub (-1567943/2000000000) (31484363/1250000000) (imul_nn (122012449/10000000000) (6101137/500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-32463041/2500000000) (32463041/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4998413871/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000168021/2000000000) := sin_encl2 _ (399/256) (iadd (4998413871/5000000000) (2000168021/2000000000) (imul_nn (156225193/156250000) (1999851099/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-158461/1000000000) (158461/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1567943/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (31484363/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4998413871/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2000168021/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1437199/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (46174417/5000000000) := imul_px (-1437199/5000000000) (46174417/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3555524403/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3666764363/10000000000) := imul_nn (3555524403/10000000000) (3666764363/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2061559851/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (685448351/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1106724297/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5079842999/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29193279803630091139/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11688540905787366467/409600000000000000) := imul_nn (29193279803630091139/1024000000000000000) (11688540905787366467/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1770163/524288) (1784653/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6943/2048) (7245/524288) (by norm_num) hx8
  have hc8r : (-9726709127/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9657797399/10000000000) := cos_encl2 _ (6943/2048) (isub (-9726709127/10000000000) (-9657797399/10000000000) (imul_py (-2423178997/2500000000) (-4845895269/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-33993139/10000000000) (33993139/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2593871373/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1162877119/5000000000) := sin_encl2 _ (6943/2048) (iadd (-2593871373/10000000000) (-1162877119/5000000000) (imul_py (-1229965121/5000000000) (-2459695369/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-133941131/10000000000) (133941131/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9726709127/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9657797399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2593871373/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1162877119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1664486817/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-799928849/2500000000) := imul_px (-1664486817/5000000000) (-799928849/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-887754461/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-385271679/5000000000) := imul_px (-887754461/10000000000) (-385271679/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1267413783/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-57240249/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3539142727/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4309299641/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7711708960302513019/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12350599349211900931/409600000000000000) := imul_nn (7711708960302513019/256000000000000000) (12350599349211900931/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5233073/1048576) (5263951/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10251/2048) (15439/1048576) (by norm_num) hx9
  have hc9r : (1373404421/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3029048929/10000000000) := cos_encl2 _ (10251/2048) (isub (1373404421/5000000000) (3029048929/10000000000) (imul_nn (1443886179/5000000000) (2888085413/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-35240879/2500000000) (35240879/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2404098067/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9530307453/10000000000) := sin_encl2 _ (10251/2048) (iadd (-2404098067/2500000000) (-9530307453/10000000000) (imul_py (-478693437/500000000) (-9572830981/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-5315441/1250000000) (5315441/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1373404421/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3029048929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2404098067/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9530307453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (34193759/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (975607683/10000000000) := imul_nn (34193759/400000000) (975607683/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3097284461/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-118638411/400000000) := imul_px (-3097284461/10000000000) (-118638411/400000000) hp9 hs9 (by norm_num)
  have hS9 : (-25785613/625000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (517685691/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (220929133/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (671669683/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3232599212053027129/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6471415403862273249/204800000000000000) := imul_nn (3232599212053027129/102400000000000000) (6471415403862273249/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (39891/262144) (47917/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (343/2048) (4013/262144) (by norm_num) hx10
  have hc10r : (983340479/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9885597841/10000000000) := cos_encl2 _ (343/2048) (isub (983340479/1000000000) (9885597841/10000000000) (imul_nn (4929461823/5000000000) (1972015797/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-3189857/1250000000) (3189857/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (303169773/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1817927869/10000000000) := sin_encl2 _ (343/2048) (iadd (303169773/2000000000) (1817927869/10000000000) (imul_nn (1666790703/10000000000) (1666986031/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-75470919/5000000000) (75470919/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (983340479/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9885597841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (303169773/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1817927869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (90428157/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3015630647/10000000000) := imul_nn (90428157/312500000) (3015630647/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (223036349/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (110912847/2000000000) := imul_nn (223036349/5000000000) (110912847/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (155070701/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1766658169/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (221982741/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1897903601/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16832025867401587963/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13478569328404657323/409600000000000000) := imul_nn (16832025867401587963/512000000000000000) (13478569328404657323/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (764999/524288) (781753/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3021/2048) (8377/524288) (by norm_num) hx11
  have hc11r : (99544647/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (222914833/2000000000) := cos_encl2 _ (3021/2048) (isub (99544647/1250000000) (222914833/2000000000) (imul_nn (191080937/2000000000) (1866263/19531250) pt27.1 hd11.1 (by norm_num)) (imul_px (-159047509/10000000000) (159047509/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9937705867/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (996951103/1000000000) := sin_encl2 _ (3021/2048) (iadd (9937705867/10000000000) (996951103/1000000000) (imul_nn (4976486569/5000000000) (9954243759/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-15267271/10000000000) (15267271/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (99544647/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (222914833/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9937705867/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (996951103/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (22277569/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (32369881/1000000000) := imul_nn (22277569/1000000000) (32369881/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (556001591/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (723845697/2500000000) := imul_nn (556001591/2000000000) (723845697/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1351953453/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (964253787/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3667938919/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4793286389/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (34885604456360577457/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (13967660278463367553/409600000000000000) := imul_nn (34885604456360577457/1024000000000000000) (13967660278463367553/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (695217/262144) (703823/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5465/2048) (4303/262144) (by norm_num) hx12
  have hc12r : (-8976236461/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412720439/5000000000) := cos_encl2 _ (5465/2048) (isub (-8976236461/10000000000) (-4412720439/5000000000) (imul_py (-139084973/156250000) (-8900239067/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-74798189/10000000000) (74798189/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4410068939/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (940582137/2000000000) := sin_encl2 _ (5465/2048) (iadd (4410068939/10000000000) (940582137/2000000000) (imul_nn (911236573/2000000000) (4556796759/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-73056963/5000000000) (73056963/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8976236461/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4412720439/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4410068939/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (940582137/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-249253721/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2357333967/10000000000) := imul_px (-249253721/1000000000) (-2357333967/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (942367/8000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (652956277/5000000000) := imul_nn (942367/8000000) (652956277/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (6605303/312500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1499681181/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4845897669/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6099198943/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36009324029389349361/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1441758033829631903/40960000000000000) := imul_nn (36009324029389349361/1024000000000000000) (1441758033829631903/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1965543/524288) (1983513/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (7713/2048) (8985/524288) (by norm_num) hx13
  have hc13r : (-821263963/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4005519597/5000000000) := cos_encl2 _ (7713/2048) (isub (-821263963/1000000000) (-4005519597/5000000000) (imul_py (-4056217529/5000000000) (-4055621883/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-25051143/2500000000) (25051143/2500000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1496527901/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1141439763/2000000000) := sin_encl2 _ (7713/2048) (iadd (-1496527901/2500000000) (-1141439763/2000000000) (imul_py (-233883381/400000000) (-2923112947/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-139027079/10000000000) (139027079/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-821263963/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4005519597/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1496527901/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1141439763/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2188295423/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-205071941/1000000000) := imul_px (-2188295423/10000000000) (-205071941/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-797513419/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-182620867/1250000000) := imul_px (-797513419/5000000000) (-182620867/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1976925727/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-551038229/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (3250870831/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4638232007/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (463121573130692981/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1854267656221548799/51200000000000000) := imul_nn (463121573130692981/12800000000000000) (1854267656221548799/51200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2498329/524288) (2516711/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (9795/2048) (9191/524288) (by norm_num) hx14
  have hc14r : (131925007/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (438775089/5000000000) := cos_encl2 _ (9795/2048) (isub (131925007/2500000000) (438775089/5000000000) (imul_nn (175642779/2500000000) (70267909/1000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-10929443/625000000) (10929443/625000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-998759983/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992286099/2000000000) := sin_encl2 _ (9795/2048) (iadd (-998759983/1000000000) (-1992286099/2000000000) (imul_py (-1995056311/2000000000) (-997374877/1000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-492731/400000000) (492731/400000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (131925007/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (438775089/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-998759983/1000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1992286099/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (64934623/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (22506087/1000000000) := imul_nn (64934623/5000000000) (22506087/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2561469373/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2451550879/10000000000) := imul_px (-2561469373/10000000000) (-2451550879/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1847056481/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-325977359/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (344700729/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (273335141/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (152801887/10000000000) (894667983/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (9451667059/10000000000) (7502035291/2500000000) hT hI14 (by norm_num)
  have e3 := icmul (454542361/2500000000) (157542609/500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (1142263839/1000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (34053661327/10000000000) := iadd (1142263839/1000000000) (34053661327/10000000000) (iadd (4802234473/5000000000) (30902809147/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-25347423047/10000000000) (-2234568429/5000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-132396709/1250000000) (-323156933/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-17930285611/5000000000) (-17160856153/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (581090387/625000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (8112652009/2500000000) := isub (581090387/625000000) (8112652009/2500000000) (isub (-12512133057/5000000000) (-1704981593/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-109013859/10000000000) (-60876209/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-35151414419/10000000000) (-33610666787/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-17630214139/5000000000) (-8417885749/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1780502289/10000000000) (24129241/78125000) hT hr14 (by norm_num)
  have v2 := imul_nx (574582237/5000000000) (77544483/625000000) hM hi14 (by norm_num)
  have hYI := isub (539790561/10000000000) (969689187/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-471455050111/2500000000) (-117627955079/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (535545349/1250000000) (8576965333/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-21221216749/5000000000) (-4888401227/2000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-1098481701/5000000000) (-131291667/1250000000) hwi hi14 (by norm_num)
  have hZ := iadd (-446393969/100000000) (-25492339471/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (6955087/1250000000) (24129241/1250000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (46139346667/1000000000) (483047068643/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-482991427947/10000000000) (-230600216371/5000000000) g3 g4 (by norm_num)
  have hPR2 : (3499087399/1250000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (51532135351/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5452808029/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (5887094417/2000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3499087399/1250000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5452808029/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (33/64) (17/32) (28105/2048) (268923/1048576) (3499087399/1250000000) (5452808029/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (28105/2048) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28105/2048) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1948090150961108847/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (1948090150961108847/204800000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (211595/65536) (212213/65536) hx2r (by norm_num)
  have hd2 := dtrig _ (3311/1024) (309/65536) (by norm_num) hx2
  have hc2r : (-1992442123/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953454859/10000000000) := cos_encl2 _ (3311/1024) (isub (-1992442123/2000000000) (-9953454859/10000000000) (imul_py (-9957888081/10000000000) (-9957777393/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-2161267/5000000000) (2161267/5000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-481859937/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-434903739/5000000000) := sin_encl2 _ (3311/1024) (iadd (-481859937/5000000000) (-434903739/5000000000) (imul_py (-229192193/2500000000) (-45837929/500000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-23475551/5000000000) (23475551/5000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1992442123/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953454859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-481859937/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-434903739/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6968466811/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3443670391/5000000000) := imul_px (-6968466811/10000000000) (-3443670391/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-337056213/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-150466863/2500000000) := imul_px (-337056213/5000000000) (-150466863/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3031533189/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1556329609/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-337056213/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-150466863/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3087649837299103769/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (3087649837299103769/204800000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2631557/1048576) (2647163/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5155/2048) (7803/1048576) (by norm_num) hx3
  have hc3r : (-2039012341/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2017201123/2500000000) := cos_encl2 _ (5155/2048) (isub (-2039012341/2500000000) (-2017201123/2500000000) (imul_py (-8112539239/10000000000) (-8112314617/10000000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-348081/80000000) (348081/80000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5786408457/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5907309607/10000000000) := sin_encl2 _ (5155/2048) (iadd (5786408457/10000000000) (5907309607/10000000000) (imul_nn (2923389043/5000000000) (2923469989/5000000000) pt40.2 hd3.1 (by norm_num)) (imul_nx (-60369629/10000000000) (60369629/10000000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2039012341/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2017201123/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5786408457/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5907309607/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-28929727/62500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-450130477/1000000000) := imul_px (-28929727/62500000) (-450130477/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (161401779/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (419067729/1250000000) := imul_nn (161401779/500000000) (419067729/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-1597223131/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-86790347/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1276961577/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (137533719/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (3896180301924831459/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (3896180301924831459/204800000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (183249/1048576) (202799/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (377/2048) (9775/1048576) (by norm_num) hx4
  have hc4r : (4906778041/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924055309/5000000000) := cos_encl2 _ (377/2048) (isub (4906778041/5000000000) (4924055309/5000000000) (imul_nn (9830619763/10000000000) (9831046937/10000000000) pt41.1 hd4.1 (by norm_num)) (imul_px (-17063681/10000000000) (17063681/10000000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1738715321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (192208817/1000000000) := sin_encl2 _ (377/2048) (iadd (1738715321/10000000000) (192208817/1000000000) (imul_nn (1830361977/10000000000) (915220757/5000000000) pt41.2 hd4.1 (by norm_num)) (imul_px (-1431979/156250000) (1431979/156250000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4906778041/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4924055309/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1738715321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (192208817/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4698745263/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4818544467/10000000000) := imul_nn (4698745263/10000000000) (4818544467/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (208124871/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (940451187/10000000000) := imul_nn (208124871/2500000000) (940451187/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (775380533/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (685979783/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1693211319/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3691125567/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (9046650505786831707/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (9046650505786831707/409600000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3394137/1048576) (3416487/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6651/2048) (11175/1048576) (by norm_num) hx5
  have hc5r : (-9955180611/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-993207191/1000000000) := cos_encl2 _ (6651/2048) (isub (-9955180611/10000000000) (-993207191/1000000000) (imul_py (-4971954307/5000000000) (-9943343907/10000000000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-11271997/10000000000) (11271997/10000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1163652723/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-951642013/10000000000) := sin_encl2 _ (6651/2048) (iadd (-1163652723/10000000000) (-951642013/10000000000) (imul_py (-1057677401/10000000000) (-211523467/2000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-52987661/5000000000) (52987661/5000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9955180611/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-993207191/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1163652723/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-951642013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4341530871/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4223882877/10000000000) := imul_px (-4341530871/10000000000) (-4223882877/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-507477907/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-25294473/625000000) := imul_px (-507477907/10000000000) (-25294473/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-1240008739/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-396991981/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2878944731/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3286413999/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (10071479976525647141/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (10071479976525647141/409600000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3008897/524288) (3021439/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (5889/1024) (6271/524288) (by norm_num) hx6
  have hc6r : (1711114557/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4338789141/5000000000) := cos_encl2 _ (5889/1024) (isub (1711114557/2000000000) (4338789141/5000000000) (imul_nn (8616267339/10000000000) (538555233/625000000) pt43.1 hd6.1 (by norm_num)) (imul_nx (-30347277/5000000000) (30347277/5000000000) pt43.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2588722337/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4970948883/10000000000) := sin_encl2 _ (5889/1024) (iadd (-2588722337/5000000000) (-4970948883/10000000000) (imul_py (-5074378271/10000000000) (-2537007643/5000000000) pt43.2 hd6.1 (by norm_num)) (imul_px (-103066403/10000000000) (103066403/10000000000) pt43.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1711114557/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4338789141/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2588722337/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4970948883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3302600829/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3444803713/10000000000) := imul_nn (3302600829/10000000000) (3444803713/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2055329271/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1918873267/10000000000) := imul_px (-2055329271/10000000000) (-1918873267/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (206259209/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2650819751/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (41180773/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (341885183/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (10937960947834664359/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (10937960947834664359/409600000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1647359/1048576) (1674497/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (811/512) (13569/1048576) (by norm_num) hx7
  have hc7r : (-10450779/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1236401/5000000000) := cos_encl2 _ (811/512) (isub (-10450779/400000000) (-1236401/5000000000) (imul_py (-6593833/500000000) (-131865617/10000000000) pt44.1 hd7.1 (by norm_num)) (imul_px (-25878563/2000000000) (25878563/2000000000) pt44.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9996586653/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (156263077/156250000) := sin_encl2 _ (811/512) (iadd (9996586653/10000000000) (156263077/156250000) (imul_nn (9998293191/10000000000) (999913039/1000000000) pt44.2 hd7.1 (by norm_num)) (imul_nx (-853269/5000000000) (853269/5000000000) pt44.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-10450779/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1236401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9996586653/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (156263077/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-95793313/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-879489/10000000000) := imul_px (-95793313/10000000000) (-879489/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (55553729/156250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1833381599/5000000000) := imul_nn (55553729/156250000) (1833381599/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1966798777/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1324970131/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1094763529/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (503430393/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (11688540905777102521/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (11688540905777102521/409600000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (223067/65536) (224869/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (6999/2048) (901/65536) (by norm_num) hx8
  have hc8r : (-4829643769/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2395869459/2500000000) := cos_encl2 _ (6999/2048) (isub (-4829643769/5000000000) (-2395869459/2500000000) (imul_py (-9621837349/10000000000) (-384837121/400000000) pt45.1 hd8.1 (by norm_num)) (imul_nx (-37450189/10000000000) (37450189/10000000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1428147751/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2591472773/10000000000) := sin_encl2 _ (6999/2048) (iadd (-1428147751/5000000000) (-2591472773/10000000000) (imul_py (-340501607/1250000000) (-2723755419/10000000000) pt45.2 hd8.1 (by norm_num)) (imul_nx (-66141323/5000000000) (66141323/5000000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4829643769/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2395869459/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1428147751/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2591472773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-206618659/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-635018531/2000000000) := imul_px (-206618659/625000000) (-635018531/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-977569319/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-429289153/5000000000) := imul_px (-977569319/10000000000) (-429289153/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1339099767/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-525152393/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3401484797/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (521965703/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3087649837300407841/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15453080452411901663/512000000000000000) := imul_nn (3087649837300407841/102400000000000000) (15453080452411901663/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2631971/524288) (2647261/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10311/2048) (7645/524288) (by norm_num) hx9
  have hc9r : (3028644079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (826399991/2500000000) := cos_encl2 _ (10311/2048) (isub (3028644079/10000000000) (826399991/2500000000) (imul_nn (3166953659/10000000000) (197955649/625000000) pt46.1 hd9.1 (by norm_num)) (imul_nx (-6915479/500000000) (6915479/500000000) pt46.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4765672509/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9437967791/10000000000) := sin_encl2 _ (10311/2048) (iadd (-4765672509/5000000000) (-9437967791/10000000000) (imul_py (-4742580301/5000000000) (-9484152207/10000000000) pt46.2 hd9.1 (by norm_num)) (imul_px (-1443263/312500000) (1443263/312500000) pt46.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3028644079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (826399991/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4765672509/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9437967791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (942554903/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (10646803/100000000) := imul_nn (942554903/10000000000) (10646803/100000000) hp9 hc9 (by norm_num)
  have hi9 : (-3069892117/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1468611463/5000000000) := imul_px (-3069892117/10000000000) (-1468611463/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-12392027/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (539527907/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (8289817/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (619251349/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1294283080771427131/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8097040479516699477/256000000000000000) := imul_nn (1294283080771427131/40960000000000000) (8097040479516699477/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (191221/1048576) (223499/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (405/2048) (16139/1048576) (by norm_num) hx10
  have hc10r : (4886851483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1967068471/2000000000) := cos_encl2 _ (405/2048) (isub (4886851483/5000000000) (1967068471/2000000000) (imul_nn (612746373/625000000) (9805103353/10000000000) pt47.1 hd10.1 (by norm_num)) (imul_px (-15119501/5000000000) (15119501/5000000000) pt47.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (906764307/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2115588877/10000000000) := sin_encl2 _ (405/2048) (iadd (906764307/5000000000) (2115588877/10000000000) (imul_nn (196444239/1000000000) (1964675101/10000000000) pt47.2 hd10.1 (by norm_num)) (imul_px (-9432111/625000000) (9432111/625000000) pt47.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4886851483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1967068471/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (906764307/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2115588877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (44939569/156250000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3000300063/10000000000) := imul_nn (44939569/156250000) (3000300063/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (21346867/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (645366599/10000000000) := imul_nn (21346867/400000000) (645366599/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (77487111/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (353982797/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (173052871/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1883869297/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (6739284664197188257/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16864397453597216679/512000000000000000) := imul_nn (6739284664197188257/204800000000000000) (16864397453597216679/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1562733/1048576) (1596307/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3085/2048) (16787/1048576) (by norm_num) hx11
  have hc11r : (96839433/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (401900789/5000000000) := cos_encl2 _ (3085/2048) (isub (96839433/2000000000) (401900789/5000000000) (imul_nn (80494763/1250000000) (644040639/10000000000) pt48.1 hd11.1 (by norm_num)) (imul_px (-159760939/10000000000) (159760939/10000000000) pt48.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4983824769/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497387423/2500000000) := sin_encl2 _ (3085/2048) (iadd (4983824769/5000000000) (2497387423/2500000000) (imul_nn (4988980099/5000000000) (1247404879/1250000000) pt48.2 hd11.1 (by norm_num)) (imul_px (-515533/500000000) (515533/500000000) pt48.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (96839433/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (401900789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4983824769/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2497387423/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (135450977/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (23344307/1000000000) := imul_nn (135450977/10000000000) (23344307/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (5576769/20000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (725300623/2500000000) := imul_nn (5576769/20000000) (725300623/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2615038529/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (736967/1953125) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (730729771/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4785071789/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (13967660278453081123/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17476348467965284469/512000000000000000) := imul_nn (13967660278453081123/409600000000000000) (17476348467965284469/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1407593/524288) (1424791/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1383/512) (8599/524288) (by norm_num) hx12
  have hc12r : (-364625823/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8974584903/10000000000) := cos_encl2 _ (1383/512) (isub (-364625823/400000000) (-8974584903/10000000000) (imul_py (-904572357/1000000000) (-2261126727/2500000000) pt49.1 hd12.1 (by norm_num)) (imul_px (-13984401/2000000000) (13984401/2000000000) pt49.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1028566581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4411562819/10000000000) := sin_encl2 _ (1383/512) (iadd (1028566581/2500000000) (4411562819/10000000000) (imul_nn (1065656967/2500000000) (170528051/400000000) pt49.2 hd12.1 (by norm_num)) (imul_nx (-18545193/1250000000) (18545193/1250000000) pt49.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-364625823/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8974584903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1028566581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4411562819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-126562429/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-18727901/78125000) := imul_px (-126562429/500000000) (-18727901/78125000) hp12 hc12 (by norm_num)
  have hi12 : (17171061/156250000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1225010563/10000000000) := imul_nn (17171061/156250000) (1225010563/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (83789949/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (10750779/78125000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4752596759/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (375630147/625000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (14417580338286026979/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1803928883103327019/51200000000000000) := imul_nn (14417580338286026979/409600000000000000) (1803928883103327019/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3967015/1048576) (4002777/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7783/2048) (17881/1048576) (by norm_num) hx13
  have hc13r : (-8012261727/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7802356949/10000000000) := cos_encl2 _ (7783/2048) (isub (-8012261727/10000000000) (-7802356949/10000000000) (imul_py (-1976971057/2500000000) (-494170903/625000000) pt50.1 hd13.1 (by norm_num)) (imul_nx (-104377499/10000000000) (104377499/10000000000) pt50.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3127873161/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-748144449/1250000000) := sin_encl2 _ (7783/2048) (iadd (-3127873161/5000000000) (-748144449/1250000000) (imul_py (-95638999/156250000) (-3060002989/5000000000) pt50.2 hd13.1 (by norm_num)) (imul_nx (-67425193/5000000000) (67425193/5000000000) pt50.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8012261727/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7802356949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3127873161/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-748144449/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2134903813/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1997299533/10000000000) := imul_px (-2134903813/10000000000) (-1997299533/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1666872243/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-383030043/2500000000) := imul_px (-1666872243/10000000000) (-383030043/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-256389233/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-621199821/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (771431129/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (223898109/500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (185426765622026159/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2320061274898799627/64000000000000000) := imul_nn (185426765622026159/5120000000000000) (2320061274898799627/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5033411/1048576) (5070397/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (9867/2048) (18493/1048576) (by norm_num) hx14
  have hc14r : (877319653/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (12282489/100000000) := cos_encl2 _ (9867/2048) (isub (877319653/10000000000) (12282489/100000000) (imul_nn (210540481/2000000000) (263216537/2500000000) pt51.1 hd14.1 (by norm_num)) (imul_nx (-5480711/312500000) (5480711/312500000) pt51.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4981493923/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9924303967/10000000000) := sin_encl2 _ (9867/2048) (iadd (-4981493923/5000000000) (-9924303967/10000000000) (imul_py (-9944419183/10000000000) (-994287263/1000000000) pt51.2 hd14.1 (by norm_num)) (imul_px (-18568663/10000000000) (18568663/10000000000) pt51.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (877319653/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (12282489/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4981493923/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9924303967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (215912139/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (315002803/10000000000) := imul_nn (215912139/10000000000) (315002803/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1277578631/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2442413881/10000000000) := imul_px (-1277578631/5000000000) (-2442413881/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-73408069/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-153098509/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (265283627/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (2035548299/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (35882463/2500000000) (222231459/2500000000) hM hS14 (by norm_num)
  have e2 := imul_nn (728105111/1000000000) (559219187/200000000) hT hI14 (by norm_num)
  have e3 := icmul (1511384973/5000000000) (2205019621/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (2611837727/2500000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (8314981107/2500000000) := iadd (2611837727/2500000000) (8314981107/2500000000) (iadd (3712290481/5000000000) (14424942593/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-25208933071/10000000000) (-4201985933/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-246492177/2500000000) (-1243517/50000000) hM hI14 (by norm_num)
  have f3 := icmul (-8943050417/2500000000) (-17096897167/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (9233564663/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (32556184443/10000000000) := isub (9233564663/10000000000) (32556184443/10000000000) (isub (-24960229671/10000000000) (-128640689/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-152579483/10000000000) (-20241763/2000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-17549239281/5000000000) (-16758799347/5000000000) hT hi14 (by norm_num)
  have hY := iadd (-7050211609/2000000000) (-33618807509/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2962993489/10000000000) (4326981863/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (572440753/5000000000) (1237654299/10000000000) hM hi14 (by norm_num)
  have hYI := isub (172533919/1000000000) (3182100357/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-377888069153/2000000000) (-942831975221/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2144241333/5000000000) (8585205079/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-29758950251/5000000000) (-40713773697/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-2193654911/10000000000) (-1047424959/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-61711555413/10000000000) (-652518729/156250000) g1 g2 (by norm_num)
  have g3 := imul_nn (46296773/5000000000) (270436367/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (230278590373/5000000000) (24139086103/500000000) hw hi14 (by norm_num)
  have hZI := isub (-241344564257/5000000000) (-460286744379/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1075576959/400000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (6329609361/1250000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4769364909/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (28953712799/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1075576959/400000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4769364909/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (33/64) (17/32) (7033/512) (268923/1048576) (1075576959/400000000) (4769364909/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (14039/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (14039/1024) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp53 rp54 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4865546633946774263/512000000000000000) := imul_nn (1214047286749113021/128000000000000000) (4865546633946774263/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3357077/1048576) (3376747/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (411/128) (9835/1048576) (by norm_num) hx2
  have hc2r : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246128547/1250000000) := cos_encl2 _ (411/128) (isub (-1996493001/2000000000) (-1246128547/1250000000) (imul_py (-1995193219/2000000000) (-4987763643/5000000000) pt52.1 hd2.1 (by norm_num)) (imul_nx (-649891/1000000000) (649891/1000000000) pt52.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-149823477/2500000000) := sin_encl2 _ (411/128) (iadd (-786461279/10000000000) (-149823477/2500000000) (imul_py (-692892833/10000000000) (-346431177/5000000000) pt52.2 hd2.1 (by norm_num)) (imul_nx (-46784223/5000000000) (46784223/5000000000) pt52.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1246128547/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-149823477/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6907417467/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6823810409/10000000000) := imul_px (-6907417467/10000000000) (-6823810409/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-108839177/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-41021731/1000000000) := imul_px (-108839177/2000000000) (-41021731/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (3092582533/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3176189591/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-108839177/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-41021731/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp56 rp57 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15423417920624076961/1024000000000000000) := imul_nn (1924219423600562267/128000000000000000) (15423417920624076961/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2586155/1048576) (2616789/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5081/2048) (15317/1048576) (by norm_num) hx3
  have hc3r : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1951386813/2500000000) := cos_encl2 _ (5081/2048) (isub (-1996414389/2500000000) (-1951386813/2500000000) (imul_py (-1974005903/2500000000) (-1973795299/2500000000) pt55.1 hd3.1 (by norm_num)) (imul_px (-11204243/1250000000) (11204243/1250000000) pt55.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6251529257/10000000000) := sin_encl2 _ (5081/2048) (iadd (6020193377/10000000000) (6251529257/10000000000) (imul_nn (3067766993/5000000000) (767023581/1250000000) pt55.2 hd3.1 (by norm_num)) (imul_nx (-115340609/10000000000) (115340609/10000000000) pt55.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1951386813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6251529257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4454922373/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4280333093/10000000000) := imul_px (-4454922373/10000000000) (-4280333093/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3301297411/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (27900097/80000000) := imul_nn (3301297411/10000000000) (27900097/80000000) hp3 hs3 (by norm_num)
  have hS3 : (-266082/1953125) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-552071751/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1378550763/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (615458963/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (973109326788731521/51200000000000000) := imul_nn (2428094573499854937/128000000000000000) (973109326788731521/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31425/262144) (41023/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (283/2048) (4799/262144) (by norm_num) hx4
  have hc4r : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (620618423/625000000) := cos_encl2 _ (283/2048) (isub (9877802113/10000000000) (620618423/625000000) (imul_nn (1980603717/2000000000) (1238084787/1250000000) pt58.1 hd4.1 (by norm_num)) (imul_px (-3152059/1250000000) (3152059/1250000000) pt58.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1558764803/10000000000) := sin_encl2 _ (283/2048) (iadd (5979447/50000000) (1558764803/10000000000) (imul_nn (1377211693/10000000000) (137744251/1000000000) pt58.2 hd4.1 (by norm_num)) (imul_px (-181322293/10000000000) (181322293/10000000000) pt58.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (620618423/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1558764803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2314081301/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4754451359/10000000000) := imul_nn (2314081301/5000000000) (4754451359/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (560324101/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (373169687/5000000000) := imul_nn (560324101/10000000000) (373169687/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1632911381/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3650307857/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3317425627/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3823634189/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp62 rp63 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2259489885267482461/102400000000000000) := imul_nn (5637861007253384001/256000000000000000) (2259489885267482461/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3327019/1048576) (3371989/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3271/1024) (22485/1048576) (by norm_num) hx5
  have hc5r : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246561671/1250000000) := cos_encl2 _ (3271/1024) (isub (-1249674831/1250000000) (-1246561671/1250000000) (imul_py (-1997218791/2000000000) (-9983798061/10000000000) pt61.1 hd5.1 (by norm_num)) (imul_nx (-11304693/10000000000) (11304693/10000000000) pt61.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889557/156250000) := sin_encl2 _ (3271/1024) (iadd (-741323811/10000000000) (-4889557/156250000) (imul_py (-527188333/10000000000) (-263533563/5000000000) pt61.2 hd5.1 (by norm_num)) (imul_nx (-107067739/5000000000) (107067739/5000000000) pt61.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1246561671/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4889557/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-265729239/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4135750829/10000000000) := imul_px (-265729239/625000000) (-4135750829/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-19704267/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-129777707/10000000000) := imul_px (-19704267/625000000) (-129777707/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-492922531/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-121360743/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (600431471/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1846928241/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5030902237701031771/204800000000000000) := imul_nn (6276533420702604863/256000000000000000) (5030902237701031771/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2971743/524288) (2996641/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11657/2048) (12449/524288) (by norm_num) hx6
  have hc6r : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8434578667/10000000000) := cos_encl2 _ (11657/2048) (isub (2041879477/2500000000) (8434578667/10000000000) (imul_nn (4149939039/5000000000) (8302218497/10000000000) pt64.1 hd6.1 (by norm_num)) (imul_nx (-13236017/1000000000) (13236017/1000000000) pt64.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343906759/2500000000) := sin_encl2 _ (11657/2048) (iadd (-1442865973/2500000000) (-1343906759/2500000000) (imul_py (-2787165587/5000000000) (-2786379877/5000000000) pt64.2 hd6.1 (by norm_num)) (imul_px (-98566359/5000000000) (98566359/5000000000) pt64.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8434578667/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1343906759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1532881027/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (406987187/1250000000) := imul_nn (1532881027/5000000000) (406987187/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-2227887791/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-2017797031/10000000000) := imul_px (-2227887791/10000000000) (-2017797031/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (32498703/156250000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (692613631/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (193567391/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1676059451/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp68 rp69 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6829658145650011989/256000000000000000) := imul_nn (6816523252137489637/256000000000000000) (6829658145650011989/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1566887/1048576) (1620825/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3113/2048) (26969/1048576) (by norm_num) hx7
  have hc7r : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30576589/400000000) := cos_encl2 _ (3113/2048) (isub (250516979/10000000000) (30576589/400000000) (imul_nn (101476383/2000000000) (507549789/10000000000) pt67.1 hd7.1 (by norm_num)) (imul_px (-32108117/1250000000) (32108117/1250000000) pt67.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000033071/2000000000) := sin_encl2 _ (3113/2048) (iadd (2492688529/2500000000) (2000033071/2000000000) (imul_nn (2495952029/2500000000) (1997422271/2000000000) pt67.2 hd7.1 (by norm_num)) (imul_px (-6527/5000000) (6527/5000000) pt67.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (30576589/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2000033071/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (5401993/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (54375199/2000000000) := imul_nn (5401993/625000000) (54375199/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (344005071/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3556714457/10000000000) := imul_nn (344005071/1000000000) (3556714457/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (27079361/125000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3042330519/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2107160137/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1308193477/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp71 rp72 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29193279803655726353/1024000000000000000) := imul_nn (7284283720501190203/256000000000000000) (29193279803655726353/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482833/1048576) (3540783/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6859/2048) (28975/1048576) (by norm_num) hx8
  have hc8r : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1215595071/1250000000) := cos_encl2 _ (6859/2048) (isub (-9842366479/10000000000) (-1215595071/1250000000) (imul_py (-4892715741/5000000000) (-1956339113/2000000000) pt70.1 hd8.1 (by norm_num)) (imul_nx (-56934997/10000000000) (56934997/10000000000) pt70.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-894617689/5000000000) := sin_encl2 _ (6859/2048) (iadd (-116540903/500000000) (-894617689/5000000000) (imul_py (-2060420037/10000000000) (-2059633401/10000000000) pt70.2 hd8.1 (by norm_num)) (imul_nx (-270398023/10000000000) (270398023/10000000000) pt70.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1215595071/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-894617689/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-815216933/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-311889929/1000000000) := imul_px (-815216933/2500000000) (-311889929/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-48263859/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-573838801/10000000000) := imul_px (-48263859/625000000) (-573838801/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-273629713/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-76568771/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (344209853/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4658935107/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp74 rp75 h1 h2
  have hx9r : (1924219423601374963/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30846835841235701329/1024000000000000000) := imul_nn (1924219423601374963/64000000000000000) (30846835841235701329/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5172311/1048576) (5233577/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5081/1024) (30633/1048576) (by norm_num) hx9
  have hc9r : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (688132307/2500000000) := cos_encl2 _ (5081/1024) (isub (2185292549/10000000000) (688132307/2500000000) (imul_nn (2468384001/10000000000) (154339861/625000000) pt73.1 hd9.1 (by norm_num)) (imul_nx (-70772863/2500000000) (70772863/2500000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1201752633/1250000000) := sin_encl2 _ (5081/1024) (iadd (-9762440013/10000000000) (-1201752633/1250000000) (imul_py (-9690298091/10000000000) (-4843081493/5000000000) pt73.2 hd9.1 (by norm_num)) (imul_px (-36070961/5000000000) (36070961/5000000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (688132307/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1201752633/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (82142519/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (856625057/10000000000) := imul_nn (82142519/1250000000) (856625057/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-303820597/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-361379491/1250000000) := imul_px (-303820597/1000000000) (-361379491/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (-4373787/100000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (390028143/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (5048657/125000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1767899179/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp77 rp78 h1 h2
  have hx10r : (806595558075486433/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16162996060277967291/512000000000000000) := imul_nn (806595558075486433/25600000000000000) (16162996060277967291/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (96163/1048576) (159837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (125/1024) (31837/1048576) (by norm_num) hx10
  have hc10r : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992511567/2000000000) := cos_encl2 _ (125/1024) (isub (4942020251/5000000000) (1992511567/2000000000) (imul_nn (992101167/1000000000) (9925586667/10000000000) pt76.1 hd10.1 (by norm_num)) (imul_px (-1155349/312500000) (1155349/312500000) pt76.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519035679/10000000000) := sin_encl2 _ (125/1024) (iadd (457875263/5000000000) (1519035679/10000000000) (imul_nn (1217112471/10000000000) (608836867/5000000000) pt76.2 hd10.1 (by norm_num)) (imul_px (-60272389/2000000000) (60272389/2000000000) pt76.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1992511567/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519035679/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1402908283/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (732927547/2500000000) := imul_nn (1402908283/5000000000) (732927547/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1039829/40000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (3492273/78125000) := imul_nn (1039829/40000000) (3492273/78125000) hp10 hs10 (by norm_num)
  have hS10 : (1184218933/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1855883237/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (66384981/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2214910123/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp80 rp81 h1 h2
  have hx11r : (4199913570304705651/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33664051734828853257/1024000000000000000) := imul_nn (4199913570304705651/128000000000000000) (33664051734828853257/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1463701/1048576) (1530475/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (731/512) (33387/1048576) (by norm_num) hx11
  have hc11r : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (870447479/5000000000) := cos_encl2 _ (731/512) (isub (277467829/2500000000) (870447479/5000000000) (imul_nn (1425021779/10000000000) (285148899/2000000000) pt79.1 hd11.1 (by norm_num)) (imul_px (-315150463/10000000000) (315150463/10000000000) pt79.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (397729479/400000000) := sin_encl2 _ (731/512) (iadd (9847427391/10000000000) (397729479/400000000) (imul_nn (9892823559/10000000000) (9897840807/10000000000) pt79.2 hd11.1 (by norm_num)) (imul_px (-5674521/1250000000) (5674521/1250000000) pt79.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (870447479/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (397729479/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (299061649/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (487004451/10000000000) := imul_nn (299061649/10000000000) (487004451/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2653449853/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (278155821/1000000000) := imul_nn (2653449853/10000000000) (278155821/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (533499903/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (167950837/400000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3317299663/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4996468333/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp83 rp84 h1 h2
  have hx12r : (8704627994204081689/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34885604456386268827/1024000000000000000) := imul_nn (8704627994204081689/256000000000000000) (34885604456386268827/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (169491/65536) (173805/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (1341/512) (2157/65536) (by norm_num) hx12
  have hc12r : (-1766044229/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-849704917/1000000000) := cos_encl2 _ (1341/512) (isub (-1766044229/2000000000) (-849704917/1000000000) (imul_py (-4332991039/5000000000) (-8661288237/10000000000) pt82.1 hd12.1 (by norm_num)) (imul_px (-164239067/10000000000) (164239067/10000000000) pt82.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (940427501/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2637645433/5000000000) := sin_encl2 _ (1341/512) (iadd (940427501/2000000000) (2637645433/5000000000) (imul_nn (623420347/1250000000) (998013119/2000000000) pt82.2 hd12.1 (by norm_num)) (imul_nx (-285225271/10000000000) (285225271/10000000000) pt82.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1766044229/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-849704917/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (940427501/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2637645433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2358613441/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-3411227/15625000) := imul_px (-2358613441/10000000000) (-3411227/15625000) hp12 hc12 (by norm_num)
  have hi12 : (1208141459/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (176133357/1250000000) := imul_nn (1208141459/10000000000) (176133357/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (154443037/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (403117129/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2262720561/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6405535189/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp86 rp87 h1 h2
  have hx13r : (8985017599184478297/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3600932402941505477/102400000000000000) := imul_nn (8985017599184478297/256000000000000000) (3600932402941505477/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3860641/1048576) (3931999/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3805/1024) (35679/1048576) (by norm_num) hx13
  have hc13r : (-268154569/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-512902183/625000000) := cos_encl2 _ (3805/1024) (isub (-268154569/312500000) (-512902183/625000000) (imul_py (-8396120781/10000000000) (-1678252071/2000000000) pt85.1 hd13.1 (by norm_num)) (imul_nx (-184825427/10000000000) (184825427/10000000000) pt85.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-571755249/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2571516389/5000000000) := sin_encl2 _ (3805/1024) (iadd (-571755249/1000000000) (-2571516389/5000000000) (imul_py (-5431864859/10000000000) (-5428720409/10000000000) pt85.2 hd13.1 (by norm_num)) (imul_nx (-285687631/10000000000) (285687631/10000000000) pt85.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-268154569/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-512902183/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-571755249/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2571516389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2196610579/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-201821063/1000000000) := imul_px (-2196610579/10000000000) (-201821063/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-365904761/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1264827359/10000000000) := imul_px (-365904761/2500000000) (-1264827359/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-377544901/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-524997/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1530911039/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (514070783/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp89 rp90 h1 h2
  have hx14r : (115557722820487037/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4631215731310144741/128000000000000000) := imul_nn (115557722820487037/3200000000000000) (4631215731310144741/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1230893/262144) (1249235/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1211/256) (9171/262144) (by norm_num) hx14
  have hc14r : (-338223/20000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (530576557/10000000000) := cos_encl2 _ (1211/256) (isub (-338223/20000000) (530576557/10000000000) (imul_nn (18067721/1000000000) (180787847/10000000000) pt88.1 hd14.1 (by norm_num)) (imul_nx (-34978871/1000000000) (34978871/1000000000) pt88.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2501172611/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9985922257/10000000000) := sin_encl2 _ (1211/256) (iadd (-2501172611/2500000000) (-9985922257/10000000000) (imul_py (-1999673131/2000000000) (-4996123523/5000000000) pt88.2 hd14.1 (by norm_num)) (imul_px (-6324789/10000000000) (6324789/10000000000) pt88.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-338223/20000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (530576557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2501172611/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9985922257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-20809559/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (130577331/10000000000) := imul_px (-20809559/5000000000) (130577331/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2462200321/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1179150101/5000000000) := imul_px (-2462200321/10000000000) (-1179150101/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1929343623/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (63976173/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (599621757/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (695601907/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp92 rp93 h1 h2
  have hx15r : (9486299854457752313/256000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (148509049895650301/4000000000000000) := imul_nn (9486299854457752313/256000000000000000) (148509049895650301/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (5913893/1048576) (5989083/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (1453/256) (37595/1048576) (by norm_num) hx15
  have hc15r : (1000177169/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8415952673/10000000000) := cos_encl2 _ (1453/256) (isub (1000177169/1250000000) (8415952673/10000000000) (imul_nn (8206046169/10000000000) (513207741/625000000) pt91.1 hd15.1 (by norm_num)) (imul_nx (-204628817/10000000000) (204628817/10000000000) pt91.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-6001781493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2704652823/5000000000) := sin_encl2 _ (1453/256) (iadd (-6001781493/10000000000) (-2704652823/5000000000) (imul_py (-5707377729/10000000000) (-570370941/1000000000) pt91.2 hd15.1 (by norm_num)) (imul_px (-73600941/2500000000) (73600941/2500000000) pt91.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1000177169/1250000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (8415952673/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-6001781493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2704652823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (14557331/80000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (998332229/5000000000) := imul_nn (14557331/80000000) (998332229/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1423908173/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-2460347/20000000) := imul_px (-1423908173/10000000000) (-2460347/20000000) hp15 hs15 (by norm_num)
  have hS15 : (-1713707/156250000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (531154201/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-51517901/625000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (97014633/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp95 rp96 h1 h2
  have hx16r : (4856189147001331763/128000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9731093267884212591/256000000000000000) := imul_nn (4856189147001331763/128000000000000000) (9731093267884212591/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (251401/1048576) (328183/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (283/1024) (38391/1048576) (by norm_num) hx16
  have hc16r : (9514180569/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9720432239/10000000000) := cos_encl2 _ (283/1024) (isub (9514180569/10000000000) (9720432239/10000000000) (imul_nn (9614082381/10000000000) (9620530427/10000000000) pt94.1 hd16.1 (by norm_num)) (imul_px (-24975453/2500000000) (24975453/2500000000) pt94.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2374564381/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3080856759/10000000000) := sin_encl2 _ (283/1024) (iadd (2374564381/10000000000) (3080856759/10000000000) (imul_nn (545359231/2000000000) (545724997/2000000000) pt94.2 hd16.1 (by norm_num)) (imul_px (-176115887/5000000000) (176115887/5000000000) pt94.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (9514180569/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (9720432239/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2374564381/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3080856759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (2088660973/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1114210117/5000000000) := imul_nn (2088660973/10000000000) (1114210117/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (521291341/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (88286243/1250000000) := imul_nn (521291341/10000000000) (88286243/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (79159349/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2176518519/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-12119803/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (282315509/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-63765191/312500000) (-896727/10000000) hM hS16 (by norm_num)
  have e2 := imul_px (-4154050643/10000000000) (7741069201/2500000000) hT hI16 (by norm_num)
  have e3 := icmul (2088660973/625000000) (1114210117/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (27224038813/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (16430568387/2500000000) := iadd (27224038813/10000000000) (16430568387/2500000000) (iadd (-1238907351/2000000000) (7516887451/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2707960933/1000000000) (59679967751/10000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (-1058683159/10000000000) (71014471/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (521291341/625000000) (88286243/78125000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (3909235321/2500000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (26198994727/5000000000) := isub (3909235321/2500000000) (26198994727/5000000000) (isub (6734395097/2500000000) (6073865091/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-208914397/2000000000) (-946424503/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (1426627787/2000000000) (9683207543/10000000000) hT hi16 (by norm_num)
  have hY := iadd (121771339/200000000) (27302447/31250000) u1 u2 (by norm_num)
  have v1 := imul_nn (7145097059/2500000000) (30551554361/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-82768353/2500000000) (-118105069/5000000000) hM hi16 (by norm_num)
  have hYI := isub (14408299187/5000000000) (30882627773/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1882193765641/10000000000) (-117175912857/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (8552246093/10000000000) (12853088379/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-419431867167/10000000000) (-764814863/19531250) hw hr16 (by norm_num)
  have g2 := imul_nn (445821183/10000000000) (226950177/2500000000) hwi hi16 (by norm_num)
  have hZ := iadd (-13093313937/312500000) (-97669352287/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (223284283/1250000000) (1432104111/5000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-66468726467/5000000000) (-97732461993/10000000000) hw hi16 (by norm_num)
  have hZI := isub (99518736257/10000000000) (33950415289/2500000000) g3 g4 (by norm_num)
  have hPR2 : (20673428303/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (60643211901/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (178488537/2500000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (19348495293/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20673428303/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (178488537/2500000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (17/32) (35/64) (14039/1024) (961549/4194304) (20673428303/10000000000) (178488537/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (14039/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (14039/1024) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp97 rp98 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4865546633946774263/512000000000000000) := imul_nn (1214047286749113021/128000000000000000) (4865546633946774263/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3357077/1048576) (3376747/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (411/128) (9835/1048576) (by norm_num) hx2
  have hc2r : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246128547/1250000000) := cos_encl2 _ (411/128) (isub (-1996493001/2000000000) (-1246128547/1250000000) (imul_py (-1995193219/2000000000) (-4987763643/5000000000) pt52.1 hd2.1 (by norm_num)) (imul_nx (-649891/1000000000) (649891/1000000000) pt52.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-149823477/2500000000) := sin_encl2 _ (411/128) (iadd (-786461279/10000000000) (-149823477/2500000000) (imul_py (-692892833/10000000000) (-346431177/5000000000) pt52.2 hd2.1 (by norm_num)) (imul_nx (-46784223/5000000000) (46784223/5000000000) pt52.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1246128547/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-149823477/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1708252693/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1350060851/2000000000) := imul_px (-1708252693/2500000000) (-1350060851/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-33645863/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-81159689/2000000000) := imul_px (-33645863/625000000) (-81159689/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (791747307/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (649939149/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-33645863/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-81159689/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15423417920624076961/1024000000000000000) := imul_nn (1924219423600562267/128000000000000000) (15423417920624076961/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2586155/1048576) (2616789/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5081/2048) (15317/1048576) (by norm_num) hx3
  have hc3r : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1951386813/2500000000) := cos_encl2 _ (5081/2048) (isub (-1996414389/2500000000) (-1951386813/2500000000) (imul_py (-1974005903/2500000000) (-1973795299/2500000000) pt55.1 hd3.1 (by norm_num)) (imul_px (-11204243/1250000000) (11204243/1250000000) pt55.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6251529257/10000000000) := sin_encl2 _ (5081/2048) (iadd (6020193377/10000000000) (6251529257/10000000000) (imul_nn (3067766993/5000000000) (767023581/1250000000) pt55.2 hd3.1 (by norm_num)) (imul_nx (-115340609/10000000000) (115340609/10000000000) pt55.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1951386813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6251529257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-109477567/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2103742369/5000000000) := imul_px (-109477567/250000000) (-2103742369/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3245111577/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (857039271/2500000000) := imul_nn (3245111577/10000000000) (857039271/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-303028363/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-957788993/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2706777769/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3022358639/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp101 rp102 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (973109326788731521/51200000000000000) := imul_nn (2428094573499854937/128000000000000000) (973109326788731521/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31425/262144) (41023/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (283/2048) (4799/262144) (by norm_num) hx4
  have hc4r : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (620618423/625000000) := cos_encl2 _ (283/2048) (isub (9877802113/10000000000) (620618423/625000000) (imul_nn (1980603717/2000000000) (1238084787/1250000000) pt58.1 hd4.1 (by norm_num)) (imul_px (-3152059/1250000000) (3152059/1250000000) pt58.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1558764803/10000000000) := sin_encl2 _ (283/2048) (iadd (5979447/50000000) (1558764803/10000000000) (imul_nn (1377211693/10000000000) (137744251/1000000000) pt58.2 hd4.1 (by norm_num)) (imul_px (-181322293/10000000000) (181322293/10000000000) pt58.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (620618423/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1558764803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4528990793/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2326286573/5000000000) := imul_nn (4528990793/10000000000) (2326286573/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (137079383/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (18258671/250000000) := imul_nn (137079383/2500000000) (18258671/250000000) hp4 hs4 (by norm_num)
  have hS4 : (3316877341/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3694784153/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3255095301/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3752705479/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2259489885267482461/102400000000000000) := imul_nn (5637861007253384001/256000000000000000) (2259489885267482461/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3327019/1048576) (3371989/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3271/1024) (22485/1048576) (by norm_num) hx5
  have hc5r : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246561671/1250000000) := cos_encl2 _ (3271/1024) (isub (-1249674831/1250000000) (-1246561671/1250000000) (imul_py (-1997218791/2000000000) (-9983798061/10000000000) pt61.1 hd5.1 (by norm_num)) (imul_nx (-11304693/10000000000) (11304693/10000000000) pt61.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889557/156250000) := sin_encl2 _ (3271/1024) (iadd (-741323811/10000000000) (-4889557/156250000) (imul_py (-527188333/10000000000) (-263533563/5000000000) pt61.2 hd5.1 (by norm_num)) (imul_nx (-107067739/5000000000) (107067739/5000000000) pt61.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1246561671/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4889557/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4146082423/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4033043851/10000000000) := imul_px (-4146082423/10000000000) (-4033043851/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-153719469/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-25310963/2000000000) := imul_px (-153719469/5000000000) (-25310963/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-414602541/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-169129849/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2947656363/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (453268833/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp105 rp106 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5030902237701031771/204800000000000000) := imul_nn (6276533420702604863/256000000000000000) (5030902237701031771/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2971743/524288) (2996641/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11657/2048) (12449/524288) (by norm_num) hx6
  have hc6r : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8434578667/10000000000) := cos_encl2 _ (11657/2048) (isub (2041879477/2500000000) (8434578667/10000000000) (imul_nn (4149939039/5000000000) (8302218497/10000000000) pt64.1 hd6.1 (by norm_num)) (imul_nx (-13236017/1000000000) (13236017/1000000000) pt64.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343906759/2500000000) := sin_encl2 _ (11657/2048) (iadd (-1442865973/2500000000) (-1343906759/2500000000) (imul_py (-2787165587/5000000000) (-2786379877/5000000000) pt64.2 hd6.1 (by norm_num)) (imul_px (-98566359/5000000000) (98566359/5000000000) pt64.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8434578667/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1343906759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1490561347/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1583004289/5000000000) := imul_nn (1490561347/5000000000) (1583004289/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2166380197/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1962089821/10000000000) := imul_px (-2166380197/10000000000) (-1962089821/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (537979403/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (35346861/125000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (390638083/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1664060843/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp107 rp108 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6829658145650011989/256000000000000000) := imul_nn (6816523252137489637/256000000000000000) (6829658145650011989/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1566887/1048576) (1620825/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3113/2048) (26969/1048576) (by norm_num) hx7
  have hc7r : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30576589/400000000) := cos_encl2 _ (3113/2048) (isub (250516979/10000000000) (30576589/400000000) (imul_nn (101476383/2000000000) (507549789/10000000000) pt67.1 hd7.1 (by norm_num)) (imul_px (-32108117/1250000000) (32108117/1250000000) pt67.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000033071/2000000000) := sin_encl2 _ (3113/2048) (iadd (2492688529/2500000000) (2000033071/2000000000) (imul_nn (2495952029/2500000000) (1997422271/2000000000) pt67.2 hd7.1 (by norm_num)) (imul_px (-6527/5000000) (6527/5000000) pt67.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (30576589/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2000033071/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (8384349/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (263734083/10000000000) := imul_nn (8384349/1000000000) (263734083/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1668515309/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (431275123/1250000000) := imul_nn (1668515309/5000000000) (431275123/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1117880551/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3091482963/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (128697087/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5114261827/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp109 rp110 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29193279803655726353/1024000000000000000) := imul_nn (7284283720501190203/256000000000000000) (29193279803655726353/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482833/1048576) (3540783/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6859/2048) (28975/1048576) (by norm_num) hx8
  have hc8r : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1215595071/1250000000) := cos_encl2 _ (6859/2048) (isub (-9842366479/10000000000) (-1215595071/1250000000) (imul_py (-4892715741/5000000000) (-1956339113/2000000000) pt70.1 hd8.1 (by norm_num)) (imul_nx (-56934997/10000000000) (56934997/10000000000) pt70.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-894617689/5000000000) := sin_encl2 _ (6859/2048) (iadd (-116540903/500000000) (-894617689/5000000000) (imul_py (-2060420037/10000000000) (-2059633401/10000000000) pt70.2 hd8.1 (by norm_num)) (imul_nx (-270398023/10000000000) (270398023/10000000000) pt70.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1215595071/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-894617689/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3156620479/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3019191201/10000000000) := imul_px (-3156620479/10000000000) (-3019191201/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-747534451/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-555493749/10000000000) := imul_px (-747534451/10000000000) (-555493749/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-920859377/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (36145881/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3370772333/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2279384039/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp111 rp112 h1 h2
  have hx9r : (1924219423601374963/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30846835841235701329/1024000000000000000) := imul_nn (1924219423601374963/64000000000000000) (30846835841235701329/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5172311/1048576) (5233577/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5081/1024) (30633/1048576) (by norm_num) hx9
  have hc9r : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (688132307/2500000000) := cos_encl2 _ (5081/1024) (isub (2185292549/10000000000) (688132307/2500000000) (imul_nn (2468384001/10000000000) (154339861/625000000) pt73.1 hd9.1 (by norm_num)) (imul_nx (-70772863/2500000000) (70772863/2500000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1201752633/1250000000) := sin_encl2 _ (5081/1024) (iadd (-9762440013/10000000000) (-1201752633/1250000000) (imul_py (-9690298091/10000000000) (-4843081493/5000000000) pt73.2 hd9.1 (by norm_num)) (imul_px (-36070961/5000000000) (36070961/5000000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (688132307/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1201752633/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (126992453/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (827714931/10000000000) := imul_nn (126992453/2000000000) (827714931/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2935669957/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2793466073/10000000000) := imul_px (-2935669957/10000000000) (-2793466073/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-35737139/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (900006693/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (54387797/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (353060401/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp113 rp114 h1 h2
  have hx10r : (806595558075486433/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16162996060277967291/512000000000000000) := imul_nn (806595558075486433/25600000000000000) (16162996060277967291/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (96163/1048576) (159837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (125/1024) (31837/1048576) (by norm_num) hx10
  have hc10r : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992511567/2000000000) := cos_encl2 _ (125/1024) (isub (4942020251/5000000000) (1992511567/2000000000) (imul_nn (992101167/1000000000) (9925586667/10000000000) pt76.1 hd10.1 (by norm_num)) (imul_px (-1155349/312500000) (1155349/312500000) pt76.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519035679/10000000000) := sin_encl2 _ (125/1024) (iadd (457875263/5000000000) (1519035679/10000000000) (imul_nn (1217112471/10000000000) (608836867/5000000000) pt76.2 hd10.1 (by norm_num)) (imul_px (-60272389/2000000000) (60272389/2000000000) pt76.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1992511567/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519035679/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (108266537/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1414054261/5000000000) := imul_nn (108266537/400000000) (1414054261/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (25077077/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (86242867/2000000000) := imul_nn (25077077/1000000000) (86242867/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2420766313/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (745623043/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (342936573/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (109825817/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp115 rp116 h1 h2
  have hx11r : (4199913570304705651/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33664051734828853257/1024000000000000000) := imul_nn (4199913570304705651/128000000000000000) (33664051734828853257/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1463701/1048576) (1530475/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (731/512) (33387/1048576) (by norm_num) hx11
  have hc11r : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (870447479/5000000000) := cos_encl2 _ (731/512) (isub (277467829/2500000000) (870447479/5000000000) (imul_nn (1425021779/10000000000) (285148899/2000000000) pt79.1 hd11.1 (by norm_num)) (imul_px (-315150463/10000000000) (315150463/10000000000) pt79.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (397729479/400000000) := sin_encl2 _ (731/512) (iadd (9847427391/10000000000) (397729479/400000000) (imul_nn (9892823559/10000000000) (9897840807/10000000000) pt79.2 hd11.1 (by norm_num)) (imul_px (-5674521/1250000000) (5674521/1250000000) pt79.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (870447479/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (397729479/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (288064029/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (469095369/10000000000) := imul_nn (288064029/10000000000) (469095369/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2555872537/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2679269299/10000000000) := imul_nn (2555872537/10000000000) (2679269299/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1354415171/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (524651323/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3241745683/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4875785639/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp117 rp118 h1 h2
  have hx12r : (8704627994204081689/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34885604456386268827/1024000000000000000) := imul_nn (8704627994204081689/256000000000000000) (34885604456386268827/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (169491/65536) (173805/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (1341/512) (2157/65536) (by norm_num) hx12
  have hc12r : (-1766044229/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-849704917/1000000000) := cos_encl2 _ (1341/512) (isub (-1766044229/2000000000) (-849704917/1000000000) (imul_py (-4332991039/5000000000) (-8661288237/10000000000) pt82.1 hd12.1 (by norm_num)) (imul_px (-164239067/10000000000) (164239067/10000000000) pt82.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (940427501/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2637645433/5000000000) := sin_encl2 _ (1341/512) (iadd (940427501/2000000000) (2637645433/5000000000) (imul_nn (623420347/1250000000) (998013119/2000000000) pt82.2 hd12.1 (by norm_num)) (imul_nx (-285225271/10000000000) (285225271/10000000000) pt82.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1766044229/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-849704917/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (940427501/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2637645433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-453758259/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-262505527/1250000000) := imul_px (-453758259/2000000000) (-262505527/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (1162132461/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (677702959/5000000000) := imul_nn (1162132461/10000000000) (677702959/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (440039047/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (65536449/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (17202649/39062500) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6231191557/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp119 rp120 h1 h2
  have hx13r : (8985017599184478297/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3600932402941505477/102400000000000000) := imul_nn (8985017599184478297/256000000000000000) (3600932402941505477/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3860641/1048576) (3931999/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3805/1024) (35679/1048576) (by norm_num) hx13
  have hc13r : (-268154569/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-512902183/625000000) := cos_encl2 _ (3805/1024) (isub (-268154569/312500000) (-512902183/625000000) (imul_py (-8396120781/10000000000) (-1678252071/2000000000) pt85.1 hd13.1 (by norm_num)) (imul_nx (-184825427/10000000000) (184825427/10000000000) pt85.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-571755249/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2571516389/5000000000) := sin_encl2 _ (3805/1024) (iadd (-571755249/1000000000) (-2571516389/5000000000) (imul_py (-5431864859/10000000000) (-5428720409/10000000000) pt85.2 hd13.1 (by norm_num)) (imul_nx (-285687631/10000000000) (285687631/10000000000) pt85.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-268154569/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-512902183/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-571755249/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2571516389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1055158421/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1938925661/10000000000) := imul_px (-1055158421/5000000000) (-1938925661/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1406120843/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-121513889/1000000000) := imul_px (-1406120843/10000000000) (-121513889/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-334055559/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (158240707/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2997757301/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (5016052667/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp121 rp122 h1 h2
  have hx14r : (115557722820487037/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4631215731310144741/128000000000000000) := imul_nn (115557722820487037/3200000000000000) (4631215731310144741/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1230893/262144) (1249235/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1211/256) (9171/262144) (by norm_num) hx14
  have hc14r : (-338223/20000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (530576557/10000000000) := cos_encl2 _ (1211/256) (isub (-338223/20000000) (530576557/10000000000) (imul_nn (18067721/1000000000) (180787847/10000000000) pt88.1 hd14.1 (by norm_num)) (imul_nx (-34978871/1000000000) (34978871/1000000000) pt88.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2501172611/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9985922257/10000000000) := sin_encl2 _ (1211/256) (iadd (-2501172611/2500000000) (-9985922257/10000000000) (imul_py (-1999673131/2000000000) (-4996123523/5000000000) pt88.2 hd14.1 (by norm_num)) (imul_px (-6324789/10000000000) (6324789/10000000000) pt88.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-338223/20000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (530576557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2501172611/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9985922257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-39937843/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (31325609/2500000000) := imul_px (-39937843/10000000000) (31325609/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1181367763/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2263033099/10000000000) := imul_px (-1181367763/5000000000) (-2263033099/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-855107819/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (283543143/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (25400871/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (172063723/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-128480487/10000000000) (774941461/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (8689379991/10000000000) (18871895369/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (-279564901/5000000000) (219279263/1250000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (4000884851/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (40272966303/10000000000) := iadd (4000884851/5000000000) (40272966303/10000000000) (iadd (535056219/625000000) (38518732199/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2930873699/1250000000) (777473083/2000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-155932749/1250000000) (-138911013/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (-8269574341/2500000000) (-15841231693/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (425664791/500000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (38213124771/10000000000) := isub (425664791/500000000) (38213124771/10000000000) (isub (-11584583783/5000000000) (5134827407/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-56777667/10000000000) (4524209/2500000000) hM hr14 (by norm_num)
  have u2 := imul_px (-4049126471/1250000000) (-30966425569/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-6489957887/2000000000) (-30948328733/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-136886567/2500000000) (1717891503/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (49503849/500000000) (133826817/1250000000) hM hi14 (by norm_num)
  have hYI := isub (-404540201/2500000000) (727814523/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1882179117203/10000000000) (-74991998291/400000000) hm hsq (by norm_num)
  have hwi := imul_nn (641418457/500000000) (4284362793/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (-11792081419/5000000000) (7517017409/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-4049126471/10000000000) (-2903102397/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-27633289309/10000000000) (1153478753/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-17110821/2500000000) (107368219/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (424273435731/10000000000) (111177286663/2500000000) hw hi14 (by norm_num)
  have hZI := isub (-27798599371/625000000) (-424058699293/10000000000) g3 g4 (by norm_num)
  have hPR2 : (23311450203/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (56525324801/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5501902903/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (36498046249/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (23311450203/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5501902903/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (35/64) (9/16) (14039/1024) (1981077/8388608) (23311450203/10000000000) (5501902903/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (14039/1024) ≤ t) (h4 : t ≤ (28105/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14039/1024) ≤ t ∧ t ≤ (28105/2048) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp53 rp54 h1 h2
  have hx2r : (4865546633933998773/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1948090150966223957/204800000000000000) := imul_nn (4865546633933998773/512000000000000000) (1948090150966223957/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3376241/1048576) (3386255/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1651/512) (5007/1048576) (by norm_num) hx2
  have hc2r : (-9969520443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992297551/2000000000) := cos_encl2 _ (1651/512) (isub (-9969520443/10000000000) (-1992297551/2000000000) (imul_py (-4982780453/5000000000) (-2491361823/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3959537/10000000000) (3959537/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-438400007/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-781618509/10000000000) := sin_encl2 _ (1651/512) (iadd (-438400007/5000000000) (-781618509/10000000000) (imul_py (-829213989/10000000000) (-414602267/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-1903441/400000000) (1903441/400000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9969520443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1992297551/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-438400007/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-781618509/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1724615103/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3409324423/5000000000) := imul_px (-1724615103/2500000000) (-3409324423/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-606706233/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-535018691/10000000000) := imul_px (-606706233/10000000000) (-535018691/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (775384897/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1590675577/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-606706233/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-535018691/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp56 rp57 h1 h2
  have hx3r : (7711708960299255971/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6175299674608443379/409600000000000000) := imul_nn (7711708960299255971/512000000000000000) (6175299674608443379/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2616783/1048576) (2632241/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2563/1024) (7729/1048576) (by norm_num) hx3
  have hc3r : (-2018218749/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7984777119/10000000000) := cos_encl2 _ (2563/1024) (isub (-2018218749/2500000000) (-7984777119/10000000000) (imul_py (-8028935113/10000000000) (-4014358501/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-43939883/10000000000) (43939883/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (737735247/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6020405657/10000000000) := sin_encl2 _ (2563/1024) (iadd (737735247/1250000000) (6020405657/10000000000) (imul_nn (2980531423/5000000000) (5961224787/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-5918087/1000000000) (5918087/1000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2018218749/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7984777119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (737735247/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6020405657/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4503577969/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4378617493/10000000000) := imul_px (-4503577969/10000000000) (-4378617493/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (323641891/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (26238877/78125000) := imul_nn (323641891/1000000000) (26238877/78125000) hp3 hs3 (by norm_num)
  have hS3 : (-1402038381/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1197266339/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2629712677/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (564711513/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4r : (9731093267874525681/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (389618030192995219/20480000000000000) := imul_nn (9731093267874525681/512000000000000000) (389618030192995219/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (20485/131072) (22907/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (339/2048) (1211/131072) (by norm_num) hx4
  have hc4r : (2461917843/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9878539663/10000000000) := cos_encl2 _ (339/2048) (isub (2461917843/2500000000) (9878539663/10000000000) (imul_nn (9862895027/10000000000) (1232914501/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3044731/2000000000) (3044731/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (31130509/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (347770803/2000000000) := sin_encl2 _ (339/2048) (iadd (31130509/200000000) (347770803/2000000000) (imul_nn (205956821/1250000000) (1647724897/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-45564559/5000000000) (45564559/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2461917843/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9878539663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (31130509/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (347770803/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4614045093/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4729862443/10000000000) := imul_nn (4614045093/10000000000) (4729862443/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (91162143/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (83256641/1000000000) := imul_nn (91162143/1250000000) (83256641/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (401500839/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (441574513/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3359009821/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (146244959/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp62 rp63 h1 h2
  have hx5r : (22594898852649231513/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (904665050579707879/40960000000000000) := imul_nn (22594898852649231513/1024000000000000000) (904665050579707879/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1685991/524288) (1697305/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (413/128) (5657/524288) (by norm_num) hx5
  have hc5r : (-199461589/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1244273153/1250000000) := cos_encl2 _ (413/128) (isub (-199461589/200000000) (-1244273153/1250000000) (imul_py (-9963922341/10000000000) (-9963342333/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-9157109/10000000000) (9157109/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-47809291/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370558769/5000000000) := sin_encl2 _ (413/128) (iadd (-47809291/500000000) (-370558769/5000000000) (imul_py (-848676381/10000000000) (-848626977/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-107509439/10000000000) (107509439/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-199461589/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1244273153/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-47809291/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-370558769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2120662709/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-516019769/1250000000) := imul_px (-2120662709/5000000000) (-516019769/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-406644231/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-76838293/2500000000) := imul_px (-406644231/10000000000) (-76838293/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-514659353/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-9305657/156250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (295236559/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3348770803/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6r : (25154511188479551719/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2014295995307179969/81920000000000000) := imul_nn (25154511188479551719/1024000000000000000) (2014295995307179969/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5992695/1048576) (6017801/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11729/2048) (12553/1048576) (by norm_num) hx6
  have hc6r : (26341293/31250000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8556218897/10000000000) := cos_encl2 _ (11729/2048) (isub (26341293/31250000) (8556218897/10000000000) (imul_nn (8492412031/10000000000) (4246510313/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-63198271/10000000000) (63198271/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1345186481/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2588509843/5000000000) := sin_encl2 _ (11729/2048) (iadd (-1345186481/2500000000) (-2588509843/5000000000) (imul_py (-105581439/200000000) (-263934683/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-50836987/5000000000) (50836987/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (26341293/31250000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8556218897/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1345186481/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2588509843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (316399229/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (330285279/1000000000) := imul_nn (316399229/1000000000) (330285279/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2077063701/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-971623857/5000000000) := imul_px (-2077063701/10000000000) (-971623857/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (133417099/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1353645371/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (875301889/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1405523089/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp68 rp69 h1 h2
  have hx7r : (27318632582574426781/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2734490236961230671/102400000000000000) := imul_nn (27318632582574426781/1024000000000000000) (2734490236961230671/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1620687/1048576) (1647921/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (399/256) (13617/1048576) (by norm_num) hx7
  have hc7r : (-1567943/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (31484363/1250000000) := cos_encl2 _ (399/256) (isub (-1567943/2000000000) (31484363/1250000000) (imul_nn (122012449/10000000000) (6101137/500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-32463041/2500000000) (32463041/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4998413871/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000168021/2000000000) := sin_encl2 _ (399/256) (iadd (4998413871/5000000000) (2000168021/2000000000) (imul_nn (156225193/156250000) (1999851099/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-158461/1000000000) (158461/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1567943/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (31484363/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4998413871/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2000168021/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-2788317/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (8958323/1000000000) := imul_px (-2788317/10000000000) (8958323/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (3449046479/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1778477221/5000000000) := imul_nn (3449046479/10000000000) (1778477221/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2131885267/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (699218493/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (270271773/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4962477531/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp71 rp72 h1 h2
  have hx8r : (29193279803630091139/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11688540905787366467/409600000000000000) := imul_nn (29193279803630091139/1024000000000000000) (11688540905787366467/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1770163/524288) (1784653/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6943/2048) (7245/524288) (by norm_num) hx8
  have hc8r : (-9726709127/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9657797399/10000000000) := cos_encl2 _ (6943/2048) (isub (-9726709127/10000000000) (-9657797399/10000000000) (imul_py (-2423178997/2500000000) (-4845895269/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-33993139/10000000000) (33993139/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2593871373/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1162877119/5000000000) := sin_encl2 _ (6943/2048) (iadd (-2593871373/10000000000) (-1162877119/5000000000) (imul_py (-1229965121/5000000000) (-2459695369/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-133941131/10000000000) (133941131/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9726709127/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9657797399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2593871373/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1162877119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3222549373/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3097423041/10000000000) := imul_px (-3222549373/10000000000) (-3097423041/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-859373757/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-7459097/100000000) := imul_px (-859373757/10000000000) (-7459097/100000000) hp8 hs8 (by norm_num)
  have hS8 : (-545332053/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-300549069/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3464974611/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4216567831/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp74 rp75 h1 h2
  have hx9r : (7711708960302513019/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12350599349211900931/409600000000000000) := imul_nn (7711708960302513019/256000000000000000) (12350599349211900931/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5233073/1048576) (5263951/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10251/2048) (15439/1048576) (by norm_num) hx9
  have hc9r : (1373404421/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3029048929/10000000000) := cos_encl2 _ (10251/2048) (isub (1373404421/5000000000) (3029048929/10000000000) (imul_nn (1443886179/5000000000) (2888085413/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-35240879/2500000000) (35240879/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2404098067/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9530307453/10000000000) := sin_encl2 _ (10251/2048) (iadd (-2404098067/2500000000) (-9530307453/10000000000) (imul_py (-478693437/500000000) (-9572830981/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-5315441/1250000000) (5315441/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1373404421/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3029048929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2404098067/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9530307453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (82599393/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (471340901/5000000000) := imul_nn (82599393/1000000000) (471340901/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1496376949/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-358232797/1250000000) := imul_px (-1496376949/5000000000) (-358232797/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (-8270943/312500000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (642132733/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (472220713/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (270141091/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp77 rp78 h1 h2
  have hx10r : (3232599212053027129/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6471415403862273249/204800000000000000) := imul_nn (3232599212053027129/102400000000000000) (6471415403862273249/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (39891/262144) (47917/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (343/2048) (4013/262144) (by norm_num) hx10
  have hc10r : (983340479/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9885597841/10000000000) := cos_encl2 _ (343/2048) (isub (983340479/1000000000) (9885597841/10000000000) (imul_nn (4929461823/5000000000) (1972015797/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-3189857/1250000000) (3189857/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (303169773/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1817927869/10000000000) := sin_encl2 _ (343/2048) (iadd (303169773/2000000000) (1817927869/10000000000) (imul_nn (1666790703/10000000000) (1666986031/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-75470919/5000000000) (75470919/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (983340479/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9885597841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (303169773/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1817927869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2791442433/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (363632869/1250000000) := imul_nn (2791442433/10000000000) (363632869/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (43030923/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (534966797/10000000000) := imul_nn (43030923/1000000000) (534966797/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2526772257/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (710239137/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (902529943/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (471418063/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp80 rp81 h1 h2
  have hx11r : (16832025867401587963/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13478569328404657323/409600000000000000) := imul_nn (16832025867401587963/512000000000000000) (13478569328404657323/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (764999/524288) (781753/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3021/2048) (8377/524288) (by norm_num) hx11
  have hc11r : (99544647/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (222914833/2000000000) := cos_encl2 _ (3021/2048) (isub (99544647/1250000000) (222914833/2000000000) (imul_nn (191080937/2000000000) (1866263/19531250) pt27.1 hd11.1 (by norm_num)) (imul_px (-159047509/10000000000) (159047509/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9937705867/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (996951103/1000000000) := sin_encl2 _ (3021/2048) (iadd (9937705867/10000000000) (996951103/1000000000) (imul_nn (4976486569/5000000000) (9954243759/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-15267271/10000000000) (15267271/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (99544647/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (222914833/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9937705867/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (996951103/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (214583337/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (4871799/156250000) := imul_nn (214583337/10000000000) (4871799/156250000) hp11 hc11 (by norm_num)
  have hi11 : (334721993/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (697227053/2500000000) := imul_nn (334721993/1250000000) (697227053/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1370677797/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3862990821/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3580305887/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (292161279/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp83 rp84 h1 h2
  have hx12r : (34885604456360577457/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (13967660278463367553/409600000000000000) := imul_nn (34885604456360577457/1024000000000000000) (13967660278463367553/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (695217/262144) (703823/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5465/2048) (4303/262144) (by norm_num) hx12
  have hc12r : (-8976236461/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412720439/5000000000) := cos_encl2 _ (5465/2048) (isub (-8976236461/10000000000) (-4412720439/5000000000) (imul_py (-139084973/156250000) (-8900239067/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-74798189/10000000000) (74798189/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4410068939/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (940582137/2000000000) := sin_encl2 _ (5465/2048) (iadd (4410068939/10000000000) (940582137/2000000000) (imul_nn (911236573/2000000000) (4556796759/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-73056963/5000000000) (73056963/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8976236461/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4412720439/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4410068939/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (940582137/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2397615147/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2267560447/10000000000) := imul_px (-2397615147/10000000000) (-2267560447/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1133098961/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1256180131/10000000000) := imul_nn (1133098961/10000000000) (1256180131/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (343740447/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (797715187/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (294587803/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1186152119/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp86 rp87 h1 h2
  have hx13r : (36009324029389349361/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1441758033829631903/40960000000000000) := imul_nn (36009324029389349361/1024000000000000000) (1441758033829631903/40960000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1965543/524288) (1983513/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (7713/2048) (8985/524288) (by norm_num) hx13
  have hc13r : (-821263963/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4005519597/5000000000) := cos_encl2 _ (7713/2048) (isub (-821263963/1000000000) (-4005519597/5000000000) (imul_py (-4056217529/5000000000) (-4055621883/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-25051143/2500000000) (25051143/2500000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1496527901/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1141439763/2000000000) := sin_encl2 _ (7713/2048) (iadd (-1496527901/2500000000) (-1141439763/2000000000) (imul_py (-233883381/400000000) (-2923112947/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-139027079/10000000000) (139027079/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-821263963/1000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4005519597/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1496527901/2500000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1141439763/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2102328887/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1970156907/10000000000) := imul_px (-2102328887/10000000000) (-1970156907/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1532366683/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-175446607/1250000000) := imul_px (-1532366683/10000000000) (-175446607/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-43964711/250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-374726533/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (636207633/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4527187739/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (4244949/250000000) (206084583/2500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (21805954491/5000000000) (62127251663/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-27330275531/10000000000) (-25612039791/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (16451431411/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (9334887551/2500000000) := iadd (16451431411/10000000000) (9334887551/2500000000) (iadd (21890853471/5000000000) (12590317999/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-12066681667/5000000000) (-5137486129/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-2122119253/10000000000) (-720703959/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (-19920766879/10000000000) (-2280805891/1250000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-69461067/156250000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (16905400003/10000000000) := isub (-69461067/156250000) (16905400003/10000000000) (isub (-2836494427/1250000000) (-753841719/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (223181837/2500000000) (492733333/5000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-10514444733/5000000000) (-4810732257/2500000000) hT hi13 (by norm_num)
  have hY := iadd (-10068081059/5000000000) (-9128731181/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-28850563169/10000000000) (-5402154847/2000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (12719879/200000000) (718296883/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-7392215013/2500000000) (-5529353637/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1885810434819/10000000000) (-1882037515639/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1713745117/2000000000) (12865447999/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (185395460533/5000000000) (396459375253/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-492864597/2500000000) (-150335383/1250000000) hwi hi13 (by norm_num)
  have hZ := iadd (184409731339/5000000000) (395256692189/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1352370149/5000000000) (-1688173389/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (66039419273/2500000000) (144487654039/5000000000) hw hi13 (by norm_num)
  have hZI := isub (-36460006047/1250000000) (-265845850481/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6986097479/2500000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (6242666001/1250000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (117314561/156250000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (14992844981/5000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6986097479/2500000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (117314561/156250000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (17/32) (35/64) (28105/2048) (4294749/16777216) (6986097479/2500000000) (117314561/156250000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (28105/2048) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28105/2048) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp53 rp54 h1 h2
  have hx2r : (1948090150961108847/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (1948090150961108847/204800000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (211595/65536) (212213/65536) hx2r (by norm_num)
  have hd2 := dtrig _ (3311/1024) (309/65536) (by norm_num) hx2
  have hc2r : (-1992442123/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953454859/10000000000) := cos_encl2 _ (3311/1024) (isub (-1992442123/2000000000) (-9953454859/10000000000) (imul_py (-9957888081/10000000000) (-9957777393/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-2161267/5000000000) (2161267/5000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-481859937/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-434903739/5000000000) := sin_encl2 _ (3311/1024) (iadd (-481859937/5000000000) (-434903739/5000000000) (imul_py (-229192193/2500000000) (-45837929/500000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-23475551/5000000000) (23475551/5000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1992442123/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953454859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-481859937/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-434903739/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6893402339/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6813150321/10000000000) := imul_px (-6893402339/10000000000) (-6813150321/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-83356359/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-595384133/10000000000) := imul_px (-83356359/1250000000) (-595384133/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3106597661/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3186849679/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-83356359/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-595384133/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp56 rp57 h1 h2
  have hx3r : (3087649837299103769/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (3087649837299103769/204800000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2631557/1048576) (2647163/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5155/2048) (7803/1048576) (by norm_num) hx3
  have hc3r : (-2039012341/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2017201123/2500000000) := cos_encl2 _ (5155/2048) (isub (-2039012341/2500000000) (-2017201123/2500000000) (imul_py (-8112539239/10000000000) (-8112314617/10000000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-348081/80000000) (348081/80000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5786408457/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5907309607/10000000000) := sin_encl2 _ (5155/2048) (iadd (5786408457/10000000000) (5907309607/10000000000) (imul_nn (2923389043/5000000000) (2923469989/5000000000) pt40.2 hd3.1 (by norm_num)) (imul_nx (-60369629/10000000000) (60369629/10000000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2039012341/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2017201123/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5786408457/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5907309607/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-181999123/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4424695639/10000000000) := imul_px (-181999123/400000000) (-4424695639/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (158654831/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3295483879/10000000000) := imul_nn (158654831/500000000) (3295483879/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-721690207/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-30946149/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (626561437/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1350049873/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp59 rp60 h1 h2
  have hx4r : (3896180301924831459/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (3896180301924831459/204800000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (183249/1048576) (202799/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (377/2048) (9775/1048576) (by norm_num) hx4
  have hc4r : (4906778041/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924055309/5000000000) := cos_encl2 _ (377/2048) (isub (4906778041/5000000000) (4924055309/5000000000) (imul_nn (9830619763/10000000000) (9831046937/10000000000) pt41.1 hd4.1 (by norm_num)) (imul_px (-17063681/10000000000) (17063681/10000000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1738715321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (192208817/1000000000) := sin_encl2 _ (377/2048) (iadd (1738715321/10000000000) (192208817/1000000000) (imul_nn (1830361977/10000000000) (915220757/5000000000) pt41.2 hd4.1 (by norm_num)) (imul_px (-1431979/156250000) (1431979/156250000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4906778041/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4924055309/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1738715321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (192208817/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (919612131/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2357646481/5000000000) := imul_nn (919612131/2000000000) (2357646481/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (25458147/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (920299251/10000000000) := imul_nn (25458147/312500000) (920299251/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3154680241/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1738723501/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (830226613/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3620398997/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp62 rp63 h1 h2
  have hx5r : (9046650505786831707/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (9046650505786831707/409600000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3394137/1048576) (3416487/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6651/2048) (11175/1048576) (by norm_num) hx5
  have hc5r : (-9955180611/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-993207191/1000000000) := cos_encl2 _ (6651/2048) (isub (-9955180611/10000000000) (-993207191/1000000000) (imul_py (-4971954307/5000000000) (-9943343907/10000000000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-11271997/10000000000) (11271997/10000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1163652723/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-951642013/10000000000) := sin_encl2 _ (6651/2048) (iadd (-1163652723/10000000000) (-951642013/10000000000) (imul_py (-1057677401/10000000000) (-211523467/2000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-52987661/5000000000) (52987661/5000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9955180611/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-993207191/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1163652723/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-951642013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2116856723/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4118987411/10000000000) := imul_px (-2116856723/5000000000) (-4118987411/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-494875219/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-394661003/10000000000) := imul_px (-494875219/10000000000) (-394661003/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-215806641/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-641540409/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2826031233/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1612868997/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6r : (10071479976525647141/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (10071479976525647141/409600000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3008897/524288) (3021439/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (5889/1024) (6271/524288) (by norm_num) hx6
  have hc6r : (1711114557/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4338789141/5000000000) := cos_encl2 _ (5889/1024) (isub (1711114557/2000000000) (4338789141/5000000000) (imul_nn (8616267339/10000000000) (538555233/625000000) pt43.1 hd6.1 (by norm_num)) (imul_nx (-30347277/5000000000) (30347277/5000000000) pt43.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2588722337/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4970948883/10000000000) := sin_encl2 _ (5889/1024) (iadd (-2588722337/5000000000) (-4970948883/10000000000) (imul_py (-5074378271/10000000000) (-2537007643/5000000000) pt43.2 hd6.1 (by norm_num)) (imul_px (-103066403/10000000000) (103066403/10000000000) pt43.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1711114557/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4338789141/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2588722337/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4970948883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3211422453/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3349699673/10000000000) := imul_nn (3211422453/10000000000) (3349699673/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-9992929/50000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-932948457/5000000000) := imul_px (-9992929/50000000) (-932948457/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (16659291/78125000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (84629977/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (827445433/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (33996027/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp68 rp69 h1 h2
  have hx7r : (10937960947834664359/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (10937960947834664359/409600000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1647359/1048576) (1674497/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (811/512) (13569/1048576) (by norm_num) hx7
  have hc7r : (-10450779/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1236401/5000000000) := cos_encl2 _ (811/512) (isub (-10450779/400000000) (-1236401/5000000000) (imul_py (-6593833/500000000) (-131865617/10000000000) pt44.1 hd7.1 (by norm_num)) (imul_px (-25878563/2000000000) (25878563/2000000000) pt44.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9996586653/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (156263077/156250000) := sin_encl2 _ (811/512) (iadd (9996586653/10000000000) (156263077/156250000) (imul_nn (9998293191/10000000000) (999913039/1000000000) pt44.2 hd7.1 (by norm_num)) (imul_nx (-853269/5000000000) (853269/5000000000) pt44.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-10450779/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1236401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9996586653/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (156263077/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-23231139/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-853151/10000000000) := imul_px (-23231139/2500000000) (-853151/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (34489633/100000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (111154791/312500000) := imul_nn (34489633/100000000) (111154791/312500000) hp7 hs7 (by norm_num)
  have hS7 : (509866173/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2707306113/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4276408733/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (614599299/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp71 rp72 h1 h2
  have hx8r : (11688540905777102521/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (11688540905777102521/409600000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (223067/65536) (224869/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (6999/2048) (901/65536) (by norm_num) hx8
  have hc8r : (-4829643769/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2395869459/2500000000) := cos_encl2 _ (6999/2048) (isub (-4829643769/5000000000) (-2395869459/2500000000) (imul_py (-9621837349/10000000000) (-384837121/400000000) pt45.1 hd8.1 (by norm_num)) (imul_nx (-37450189/10000000000) (37450189/10000000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1428147751/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2591472773/10000000000) := sin_encl2 _ (6999/2048) (iadd (-1428147751/5000000000) (-2591472773/10000000000) (imul_py (-340501607/1250000000) (-2723755419/10000000000) pt45.2 hd8.1 (by norm_num)) (imul_nx (-66141323/5000000000) (66141323/5000000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4829643769/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2395869459/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1428147751/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2591472773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-800052993/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3073587469/10000000000) := imul_px (-800052993/2500000000) (-3073587469/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-946317317/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1298641/15625000) := imul_px (-946317317/10000000000) (-1298641/15625000) hp8 hs8 (by norm_num)
  have hS8 : (-14509341/125000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-91570339/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (416261427/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (510708019/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp74 rp75 h1 h2
  have hx9r : (3087649837300407841/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15453080452411901663/512000000000000000) := imul_nn (3087649837300407841/102400000000000000) (15453080452411901663/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2631971/524288) (2647261/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10311/2048) (7645/524288) (by norm_num) hx9
  have hc9r : (3028644079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (826399991/2500000000) := cos_encl2 _ (10311/2048) (isub (3028644079/10000000000) (826399991/2500000000) (imul_nn (3166953659/10000000000) (197955649/625000000) pt46.1 hd9.1 (by norm_num)) (imul_nx (-6915479/500000000) (6915479/500000000) pt46.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4765672509/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9437967791/10000000000) := sin_encl2 _ (10311/2048) (iadd (-4765672509/5000000000) (-9437967791/10000000000) (imul_py (-4742580301/5000000000) (-9484152207/10000000000) pt46.2 hd9.1 (by norm_num)) (imul_px (-1443263/312500000) (1443263/312500000) pt46.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3028644079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (826399991/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4765672509/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9437967791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (113843089/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (514374149/5000000000) := imul_nn (113843089/1250000000) (514374149/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-148314301/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2838094881/10000000000) := imul_px (-148314301/500000000) (-2838094881/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-31250321/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (331233471/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (90951349/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1247569271/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp77 rp78 h1 h2
  have hx10r : (1294283080771427131/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8097040479516699477/256000000000000000) := imul_nn (1294283080771427131/40960000000000000) (8097040479516699477/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (191221/1048576) (223499/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (405/2048) (16139/1048576) (by norm_num) hx10
  have hc10r : (4886851483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1967068471/2000000000) := cos_encl2 _ (405/2048) (isub (4886851483/5000000000) (1967068471/2000000000) (imul_nn (612746373/625000000) (9805103353/10000000000) pt47.1 hd10.1 (by norm_num)) (imul_px (-15119501/5000000000) (15119501/5000000000) pt47.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (906764307/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2115588877/10000000000) := sin_encl2 _ (405/2048) (iadd (906764307/5000000000) (2115588877/10000000000) (imul_nn (196444239/1000000000) (1964675101/10000000000) pt47.2 hd10.1 (by norm_num)) (imul_px (-9432111/625000000) (9432111/625000000) pt47.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4886851483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1967068471/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (906764307/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2115588877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2774494671/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (180892133/625000000) := imul_nn (2774494671/10000000000) (180892133/625000000) hp10 hc10 (by norm_num)
  have hi10 : (128703151/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (155640087/2500000000) := imul_nn (128703151/2500000000) (155640087/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2524492103/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (355674107/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (439309/5000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1870129619/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp80 rp81 h1 h2
  have hx11r : (6739284664197188257/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16864397453597216679/512000000000000000) := imul_nn (6739284664197188257/204800000000000000) (16864397453597216679/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1562733/1048576) (1596307/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3085/2048) (16787/1048576) (by norm_num) hx11
  have hc11r : (96839433/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (401900789/5000000000) := cos_encl2 _ (3085/2048) (isub (96839433/2000000000) (401900789/5000000000) (imul_nn (80494763/1250000000) (644040639/10000000000) pt48.1 hd11.1 (by norm_num)) (imul_px (-159760939/10000000000) (159760939/10000000000) pt48.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4983824769/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497387423/2500000000) := sin_encl2 _ (3085/2048) (iadd (4983824769/5000000000) (2497387423/2500000000) (imul_nn (4988980099/5000000000) (1247404879/1250000000) pt48.2 hd11.1 (by norm_num)) (imul_px (-515533/500000000) (515533/500000000) pt48.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (96839433/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (401900789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4983824769/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2497387423/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (130469903/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (224858453/10000000000) := imul_nn (130469903/10000000000) (224858453/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (53716889/200000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2794513903/10000000000) := imul_nn (53716889/200000000) (2794513903/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1327481003/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3781599523/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (71289249/200000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2332321761/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp83 rp84 h1 h2
  have hx12r : (13967660278453081123/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17476348467965284469/512000000000000000) := imul_nn (13967660278453081123/409600000000000000) (17476348467965284469/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1407593/524288) (1424791/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1383/512) (8599/524288) (by norm_num) hx12
  have hc12r : (-364625823/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8974584903/10000000000) := cos_encl2 _ (1383/512) (isub (-364625823/400000000) (-8974584903/10000000000) (imul_py (-904572357/1000000000) (-2261126727/2500000000) pt49.1 hd12.1 (by norm_num)) (imul_px (-13984401/2000000000) (13984401/2000000000) pt49.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1028566581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4411562819/10000000000) := sin_encl2 _ (1383/512) (iadd (1028566581/2500000000) (4411562819/10000000000) (imul_nn (1065656967/2500000000) (170528051/400000000) pt49.2 hd12.1 (by norm_num)) (imul_nx (-18545193/1250000000) (18545193/1250000000) pt49.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-364625823/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8974584903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1028566581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4411562819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-243485229/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-288235087/1250000000) := imul_px (-243485229/1000000000) (-288235087/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (1057097057/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1178359091/10000000000) := imul_nn (1057097057/10000000000) (1178359091/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (55027429/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1475718827/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4621559507/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5843002613/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp86 rp87 h1 h2
  have hx13r : (14417580338286026979/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1803928883103327019/51200000000000000) := imul_nn (14417580338286026979/409600000000000000) (1803928883103327019/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3967015/1048576) (4002777/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7783/2048) (17881/1048576) (by norm_num) hx13
  have hc13r : (-8012261727/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7802356949/10000000000) := cos_encl2 _ (7783/2048) (isub (-8012261727/10000000000) (-7802356949/10000000000) (imul_py (-1976971057/2500000000) (-494170903/625000000) pt50.1 hd13.1 (by norm_num)) (imul_nx (-104377499/10000000000) (104377499/10000000000) pt50.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3127873161/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-748144449/1250000000) := sin_encl2 _ (7783/2048) (iadd (-3127873161/5000000000) (-748144449/1250000000) (imul_py (-95638999/156250000) (-3060002989/5000000000) pt50.2 hd13.1 (by norm_num)) (imul_nx (-67425193/5000000000) (67425193/5000000000) pt50.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8012261727/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7802356949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3127873161/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-748144449/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2051034751/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1918835629/10000000000) := imul_px (-2051034751/10000000000) (-1918835629/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1601389663/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1471930837/10000000000) := imul_px (-1601389663/10000000000) (-1471930837/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-366185007/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-221558401/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (755042461/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (136595993/312500000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp89 rp90 h1 h2
  have hx14r : (185426765622026159/5120000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2320061274898799627/64000000000000000) := imul_nn (185426765622026159/5120000000000000) (2320061274898799627/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5033411/1048576) (5070397/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (9867/2048) (18493/1048576) (by norm_num) hx14
  have hc14r : (877319653/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (12282489/100000000) := cos_encl2 _ (9867/2048) (isub (877319653/10000000000) (12282489/100000000) (imul_nn (210540481/2000000000) (263216537/2500000000) pt51.1 hd14.1 (by norm_num)) (imul_nx (-5480711/312500000) (5480711/312500000) pt51.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4981493923/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9924303967/10000000000) := sin_encl2 _ (9867/2048) (iadd (-4981493923/5000000000) (-9924303967/10000000000) (imul_py (-9944419183/10000000000) (-994287263/1000000000) pt51.2 hd14.1 (by norm_num)) (imul_px (-18568663/10000000000) (18568663/10000000000) pt51.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (877319653/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (12282489/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4981493923/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9924303967/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (51797497/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (151138851/5000000000) := imul_nn (51797497/2500000000) (151138851/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-15324607/62500000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2343748273/10000000000) := imul_px (-15324607/62500000) (-2343748273/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1623735047/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1408391/100000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (142058181/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (2027323503/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (63817717/10000000000) (190281451/2500000000) hM hS14 (by norm_num)
  have e2 := imul_nn (3898969899/5000000000) (27847980853/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (362582479/1250000000) (1057971957/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (10762417347/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (6568198897/2000000000) := iadd (10762417347/10000000000) (6568198897/2000000000) (iadd (1572351503/2000000000) (28609106657/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11152078697/5000000000) (-483188831/2500000000) hT hS14 (by norm_num)
  have f2 := imul_py (-950307893/10000000000) (-257480453/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-107272249/31250000) (-16406237911/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (10765798881/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (33344672249/10000000000) := isub (10765798881/10000000000) (33344672249/10000000000) (isub (-22046676941/10000000000) (-982447431/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-141692673/10000000000) (-93882963/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-33680612823/10000000000) (-6432719259/2000000000) hT hi14 (by norm_num)
  have hY := iadd (-4227788187/1250000000) (-16128739629/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (56865963/200000000) (41521857/100000000) hT hr14 (by norm_num)
  have v2 := imul_nx (132751367/1250000000) (45973821/400000000) hM hi14 (by norm_num)
  have hYI := isub (13551621/80000000) (772543691/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-94471529007/500000000) (-1885654184817/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2144241333/2500000000) (6438903809/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-28556636693/5000000000) (-4883608349/1250000000) hw hr14 (by norm_num)
  have g2 := imul_px (-3157557453/10000000000) (-15704881/78125000) hwi hi14 (by norm_num)
  have hZ := iadd (-60270830839/10000000000) (-1026977289/250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (88853067/5000000000) (38926741/1000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (220974936957/5000000000) (463276497511/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-463098791377/10000000000) (-55195075813/1250000000) g3 g4 (by norm_num)
  have hPR2 : (2653240203/1000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (49507628831/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3232085537/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (14934679497/5000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2653240203/1000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3232085537/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (17/32) (35/64) (7033/512) (2064475/8388608) (2653240203/1000000000) (3232085537/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (14039/1024) ≤ t) (h4 : t ≤ (28105/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14039/1024) ≤ t ∧ t ≤ (28105/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp97 rp98 h1 h2
  have hx2r : (4865546633933998773/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1948090150966223957/204800000000000000) := imul_nn (4865546633933998773/512000000000000000) (1948090150966223957/204800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3376241/1048576) (3386255/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1651/512) (5007/1048576) (by norm_num) hx2
  have hc2r : (-9969520443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1992297551/2000000000) := cos_encl2 _ (1651/512) (isub (-9969520443/10000000000) (-1992297551/2000000000) (imul_py (-4982780453/5000000000) (-2491361823/2500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-3959537/10000000000) (3959537/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-438400007/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-781618509/10000000000) := sin_encl2 _ (1651/512) (iadd (-438400007/5000000000) (-781618509/10000000000) (imul_py (-829213989/10000000000) (-414602267/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-1903441/400000000) (1903441/400000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9969520443/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1992297551/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-438400007/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-781618509/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3412075101/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6745198293/10000000000) := imul_px (-3412075101/5000000000) (-6745198293/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-300085397/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-66156933/1250000000) := imul_px (-300085397/5000000000) (-66156933/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (1587924899/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3254801707/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-300085397/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-66156933/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (7711708960299255971/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (6175299674608443379/409600000000000000) := imul_nn (7711708960299255971/512000000000000000) (6175299674608443379/409600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2616783/1048576) (2632241/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2563/1024) (7729/1048576) (by norm_num) hx3
  have hc3r : (-2018218749/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7984777119/10000000000) := cos_encl2 _ (2563/1024) (isub (-2018218749/2500000000) (-7984777119/10000000000) (imul_py (-8028935113/10000000000) (-4014358501/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-43939883/10000000000) (43939883/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (737735247/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6020405657/10000000000) := sin_encl2 _ (2563/1024) (iadd (737735247/1250000000) (6020405657/10000000000) (imul_nn (2980531423/5000000000) (5961224787/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-5918087/1000000000) (5918087/1000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2018218749/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7984777119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (737735247/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6020405657/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4426930191/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1076024101/2500000000) := imul_px (-4426930191/10000000000) (-1076024101/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (198833579/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1650707807/5000000000) := imul_nn (198833579/625000000) (1650707807/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1251080393/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1049294697/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (258116647/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (55443203/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp101 rp102 h1 h2
  have hx4r : (9731093267874525681/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (389618030192995219/20480000000000000) := imul_nn (9731093267874525681/512000000000000000) (389618030192995219/20480000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (20485/131072) (22907/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (339/2048) (1211/131072) (by norm_num) hx4
  have hc4r : (2461917843/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9878539663/10000000000) := cos_encl2 _ (339/2048) (isub (2461917843/2500000000) (9878539663/10000000000) (imul_nn (9862895027/10000000000) (1232914501/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3044731/2000000000) (3044731/2000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (31130509/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (347770803/2000000000) := sin_encl2 _ (339/2048) (iadd (31130509/200000000) (347770803/2000000000) (imul_nn (205956821/1250000000) (1647724897/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-45564559/5000000000) (45564559/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2461917843/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9878539663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (31130509/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (347770803/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (282198487/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (57856389/125000000) := imul_nn (282198487/625000000) (57856389/125000000) hp4 hc4 (by norm_num)
  have hi4 : (713669837/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (814726207/10000000000) := imul_nn (713669837/10000000000) (814726207/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3264095399/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3579216423/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3294836307/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3586886357/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (22594898852649231513/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (904665050579707879/40960000000000000) := imul_nn (22594898852649231513/1024000000000000000) (904665050579707879/40960000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1685991/524288) (1697305/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (413/128) (5657/524288) (by norm_num) hx5
  have hc5r : (-199461589/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1244273153/1250000000) := cos_encl2 _ (413/128) (isub (-199461589/200000000) (-1244273153/1250000000) (imul_py (-9963922341/10000000000) (-9963342333/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-9157109/10000000000) (9157109/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-47809291/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-370558769/5000000000) := sin_encl2 _ (413/128) (iadd (-47809291/500000000) (-370558769/5000000000) (imul_py (-848676381/10000000000) (-848626977/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-107509439/10000000000) (107509439/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-199461589/200000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1244273153/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-47809291/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-370558769/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-206799843/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-402563973/1000000000) := imul_px (-206799843/500000000) (-402563973/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-198272839/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-149860191/5000000000) := imul_px (-198272839/5000000000) (-149860191/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-871901461/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-446423307/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2898290629/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (131486639/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp105 rp106 h1 h2
  have hx6r : (25154511188479551719/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2014295995307179969/81920000000000000) := imul_nn (25154511188479551719/1024000000000000000) (2014295995307179969/81920000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5992695/1048576) (6017801/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11729/2048) (12553/1048576) (by norm_num) hx6
  have hc6r : (26341293/31250000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8556218897/10000000000) := cos_encl2 _ (11729/2048) (isub (26341293/31250000) (8556218897/10000000000) (imul_nn (8492412031/10000000000) (4246510313/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-63198271/10000000000) (63198271/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1345186481/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2588509843/5000000000) := sin_encl2 _ (11729/2048) (iadd (-1345186481/2500000000) (-2588509843/5000000000) (imul_py (-105581439/200000000) (-263934683/500000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-50836987/5000000000) (50836987/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (26341293/31250000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8556218897/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1345186481/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2588509843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (769160249/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3211667529/10000000000) := imul_nn (769160249/2500000000) (3211667529/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2019720063/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1889598657/10000000000) := imul_px (-2019720063/10000000000) (-1889598657/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (440947907/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1382622111/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (439285283/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (698783659/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp107 rp108 h1 h2
  have hx7r : (27318632582574426781/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (2734490236961230671/102400000000000000) := imul_nn (27318632582574426781/1024000000000000000) (2734490236961230671/102400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1620687/1048576) (1647921/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (399/256) (13617/1048576) (by norm_num) hx7
  have hc7r : (-1567943/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (31484363/1250000000) := cos_encl2 _ (399/256) (isub (-1567943/2000000000) (31484363/1250000000) (imul_nn (122012449/10000000000) (6101137/500000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-32463041/2500000000) (32463041/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4998413871/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000168021/2000000000) := sin_encl2 _ (399/256) (iadd (4998413871/5000000000) (2000168021/2000000000) (imul_nn (156225193/156250000) (1999851099/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-158461/1000000000) (158461/1000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1567943/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (31484363/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4998413871/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2000168021/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-540963/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (21725117/2500000000) := imul_px (-540963/2000000000) (21725117/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (836439247/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1725216891/5000000000) := imul_nn (836439247/2500000000) (1725216891/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (13762717/62500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (285214469/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2112163777/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (48480011/100000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp109 rp110 h1 h2
  have hx8r : (29193279803630091139/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (11688540905787366467/409600000000000000) := imul_nn (29193279803630091139/1024000000000000000) (11688540905787366467/409600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1770163/524288) (1784653/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6943/2048) (7245/524288) (by norm_num) hx8
  have hc8r : (-9726709127/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9657797399/10000000000) := cos_encl2 _ (6943/2048) (isub (-9726709127/10000000000) (-9657797399/10000000000) (imul_py (-2423178997/2500000000) (-4845895269/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-33993139/10000000000) (33993139/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2593871373/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1162877119/5000000000) := sin_encl2 _ (6943/2048) (iadd (-2593871373/10000000000) (-1162877119/5000000000) (imul_py (-1229965121/5000000000) (-2459695369/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-133941131/10000000000) (133941131/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9726709127/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9657797399/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2593871373/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1162877119/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1559763563/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1499200763/5000000000) := imul_px (-1559763563/5000000000) (-1499200763/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-831900287/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-722063713/10000000000) := imul_px (-831900287/10000000000) (-722063713/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-458746203/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-36564209/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3392427267/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4125937387/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp111 rp112 h1 h2
  have hx9r : (7711708960302513019/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (12350599349211900931/409600000000000000) := imul_nn (7711708960302513019/256000000000000000) (12350599349211900931/409600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5233073/1048576) (5263951/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10251/2048) (15439/1048576) (by norm_num) hx9
  have hc9r : (1373404421/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3029048929/10000000000) := cos_encl2 _ (10251/2048) (isub (1373404421/5000000000) (3029048929/10000000000) (imul_nn (1443886179/5000000000) (2888085413/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-35240879/2500000000) (35240879/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2404098067/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9530307453/10000000000) := sin_encl2 _ (10251/2048) (iadd (-2404098067/2500000000) (-9530307453/10000000000) (imul_py (-478693437/500000000) (-9572830981/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-5315441/1250000000) (5315441/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1373404421/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3029048929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2404098067/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9530307453/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (39905869/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (455433679/5000000000) := imul_nn (39905869/500000000) (455433679/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-18073449/62500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1384571053/5000000000) := imul_px (-18073449/62500000) (-1384571053/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-59687513/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (382305261/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (500675427/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1356795281/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp113 rp114 h1 h2
  have hx10r : (3232599212053027129/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (6471415403862273249/204800000000000000) := imul_nn (3232599212053027129/102400000000000000) (6471415403862273249/204800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (39891/262144) (47917/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (343/2048) (4013/262144) (by norm_num) hx10
  have hc10r : (983340479/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9885597841/10000000000) := cos_encl2 _ (343/2048) (isub (983340479/1000000000) (9885597841/10000000000) (imul_nn (4929461823/5000000000) (1972015797/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-3189857/1250000000) (3189857/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (303169773/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1817927869/10000000000) := sin_encl2 _ (343/2048) (iadd (303169773/2000000000) (1817927869/10000000000) (imul_nn (1666790703/10000000000) (1666986031/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-75470919/5000000000) (75470919/5000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (983340479/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9885597841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (303169773/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1817927869/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2692797251/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2806261601/10000000000) := imul_nn (2692797251/10000000000) (2806261601/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (415102779/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (258030989/5000000000) := imul_nn (415102779/10000000000) (258030989/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (102936889/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3570872123/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (457889103/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1872857259/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp115 rp116 h1 h2
  have hx11r : (16832025867401587963/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (13478569328404657323/409600000000000000) := imul_nn (16832025867401587963/512000000000000000) (13478569328404657323/409600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (764999/524288) (781753/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3021/2048) (8377/524288) (by norm_num) hx11
  have hc11r : (99544647/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (222914833/2000000000) := cos_encl2 _ (3021/2048) (isub (99544647/1250000000) (222914833/2000000000) (imul_nn (191080937/2000000000) (1866263/19531250) pt27.1 hd11.1 (by norm_num)) (imul_px (-159047509/10000000000) (159047509/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9937705867/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (996951103/1000000000) := sin_encl2 _ (3021/2048) (iadd (9937705867/10000000000) (996951103/1000000000) (imul_nn (4976486569/5000000000) (9954243759/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-15267271/10000000000) (15267271/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (99544647/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (222914833/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9937705867/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (996951103/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (206692301/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (150164597/5000000000) := imul_nn (206692301/10000000000) (150164597/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (515860813/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2686349013/10000000000) := imul_nn (515860813/2000000000) (2686349013/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1390057263/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3871201317/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3495082271/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (35618799/78125000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp117 rp118 h1 h2
  have hx12r : (34885604456360577457/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (13967660278463367553/409600000000000000) := imul_nn (34885604456360577457/1024000000000000000) (13967660278463367553/409600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (695217/262144) (703823/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5465/2048) (4303/262144) (by norm_num) hx12
  have hc12r : (-8976236461/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4412720439/5000000000) := cos_encl2 _ (5465/2048) (isub (-8976236461/10000000000) (-4412720439/5000000000) (imul_py (-139084973/156250000) (-8900239067/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-74798189/10000000000) (74798189/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4410068939/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (940582137/2000000000) := sin_encl2 _ (5465/2048) (iadd (4410068939/10000000000) (940582137/2000000000) (imul_nn (911236573/2000000000) (4556796759/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-73056963/5000000000) (73056963/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-8976236461/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4412720439/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4410068939/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (940582137/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1153153857/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2181206169/10000000000) := imul_px (-1153153857/5000000000) (-2181206169/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (544973883/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (604170759/5000000000) := imul_nn (544973883/5000000000) (604170759/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (118451703/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (422498787/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4585030037/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (576754779/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-191444763/2500000000) (-2591131/125000000) hM hS12 (by norm_num)
  have e2 := imul_nn (3928786419/625000000) (39574445957/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-3459461571/1250000000) (-6543618507/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (8604777771/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (26383563703/5000000000) := iadd (8604777771/2500000000) (26383563703/5000000000) (iadd (15523700913/2500000000) (39470800717/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1623968221/2500000000) (11596023837/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-2613420093/10000000000) (-2005950641/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (1634921649/1250000000) (1812512277/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-5998274691/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (509043783/400000000) := isub (-5998274691/10000000000) (509043783/400000000) (isub (340072941/400000000) (25805467767/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (477138849/5000000000) (1045045683/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (2988628259/2000000000) (3316449059/2000000000) hT hi12 (by norm_num)
  have hY := iadd (15897418993/10000000000) (8813645489/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-31649794093/10000000000) (-29904251373/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-547529751/10000000000) (-476852147/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-15586470973/5000000000) (-14678360811/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1885795786381/10000000000) (-941011433601/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6426544189/5000000000) (3430786133/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (205253994407/5000000000) (108730634229/2500000000) hw hr12 (by norm_num)
  have g2 := imul_nn (175114937/1250000000) (1036390331/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (41190890831/1000000000) (218497658789/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1978112131/5000000000) (-1401761783/5000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-56967133579/2500000000) (-102565330983/5000000000) hw hi12 (by norm_num)
  have hZI := isub (25146804713/1250000000) (900260043/40000000) g3 g4 (by norm_num)
  have hPR2 : (7116486031/2500000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (1495409613/312500000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5038565413/5000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (7468879253/2500000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7116486031/2500000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5038565413/5000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (35/64) (9/16) (28105/2048) (4310651/16777216) (7116486031/2500000000) (5038565413/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (28105/2048) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28105/2048) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp97 rp98 h1 h2
  have hx2r : (1948090150961108847/204800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (1948090150961108847/204800000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (211595/65536) (212213/65536) hx2r (by norm_num)
  have hd2 := dtrig _ (3311/1024) (309/65536) (by norm_num) hx2
  have hc2r : (-1992442123/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953454859/10000000000) := cos_encl2 _ (3311/1024) (isub (-1992442123/2000000000) (-9953454859/10000000000) (imul_py (-9957888081/10000000000) (-9957777393/10000000000) pt39.1 hd2.1 (by norm_num)) (imul_nx (-2161267/5000000000) (2161267/5000000000) pt39.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-481859937/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-434903739/5000000000) := sin_encl2 _ (3311/1024) (iadd (-481859937/5000000000) (-434903739/5000000000) (imul_py (-229192193/2500000000) (-45837929/500000000) pt39.2 hd2.1 (by norm_num)) (imul_nx (-23475551/5000000000) (23475551/5000000000) pt39.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1992442123/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953454859/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-481859937/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-434903739/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1363829323/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6739758997/10000000000) := imul_px (-1363829323/2000000000) (-6739758997/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-131933511/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-588970649/10000000000) := imul_px (-131933511/2000000000) (-588970649/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (636170677/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3260241003/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-131933511/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-588970649/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp99 rp100 h1 h2
  have hx3r : (3087649837299103769/204800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (3087649837299103769/204800000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2631557/1048576) (2647163/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5155/2048) (7803/1048576) (by norm_num) hx3
  have hc3r : (-2039012341/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2017201123/2500000000) := cos_encl2 _ (5155/2048) (isub (-2039012341/2500000000) (-2017201123/2500000000) (imul_py (-8112539239/10000000000) (-8112314617/10000000000) pt40.1 hd3.1 (by norm_num)) (imul_px (-348081/80000000) (348081/80000000) pt40.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5786408457/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5907309607/10000000000) := sin_encl2 _ (5155/2048) (iadd (5786408457/10000000000) (5907309607/10000000000) (imul_nn (2923389043/5000000000) (2923469989/5000000000) pt40.2 hd3.1 (by norm_num)) (imul_nx (-60369629/10000000000) (60369629/10000000000) pt40.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2039012341/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2017201123/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5786408457/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5907309607/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4472540599/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1087347583/2500000000) := imul_px (-4472540599/10000000000) (-1087347583/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (779773169/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (129575881/400000000) := imul_nn (779773169/2500000000) (129575881/400000000) hp3 hs3 (by norm_num)
  have hS3 : (-645843607/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1089149329/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2459425121/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (331303297/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp101 rp102 h1 h2
  have hx4r : (3896180301924831459/204800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (3896180301924831459/204800000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (183249/1048576) (202799/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (377/2048) (9775/1048576) (by norm_num) hx4
  have hc4r : (4906778041/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4924055309/5000000000) := cos_encl2 _ (377/2048) (isub (4906778041/5000000000) (4924055309/5000000000) (imul_nn (9830619763/10000000000) (9831046937/10000000000) pt41.1 hd4.1 (by norm_num)) (imul_px (-17063681/10000000000) (17063681/10000000000) pt41.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1738715321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (192208817/1000000000) := sin_encl2 _ (377/2048) (iadd (1738715321/10000000000) (192208817/1000000000) (imul_nn (1830361977/10000000000) (915220757/5000000000) pt41.2 hd4.1 (by norm_num)) (imul_px (-1431979/156250000) (1431979/156250000) pt41.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4906778041/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4924055309/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1738715321/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (192208817/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4499533867/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2307126917/5000000000) := imul_nn (4499533867/10000000000) (2307126917/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (159440847/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (112572389/1250000000) := imul_nn (159440847/2000000000) (112572389/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (3207846653/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (705020901/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (814157339/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (221937843/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (9046650505786831707/409600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (9046650505786831707/409600000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3394137/1048576) (3416487/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6651/2048) (11175/1048576) (by norm_num) hx5
  have hc5r : (-9955180611/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-993207191/1000000000) := cos_encl2 _ (6651/2048) (isub (-9955180611/10000000000) (-993207191/1000000000) (imul_py (-4971954307/5000000000) (-9943343907/10000000000) pt42.1 hd5.1 (by norm_num)) (imul_nx (-11271997/10000000000) (11271997/10000000000) pt42.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1163652723/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-951642013/10000000000) := sin_encl2 _ (6651/2048) (iadd (-1163652723/10000000000) (-951642013/10000000000) (imul_py (-1057677401/10000000000) (-211523467/2000000000) pt42.2 hd5.1 (by norm_num)) (imul_nx (-52987661/5000000000) (52987661/5000000000) pt42.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9955180611/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-993207191/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1163652723/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-951642013/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4128573923/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2008348367/5000000000) := imul_px (-4128573923/10000000000) (-2008348367/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-120646387/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-384860017/10000000000) := imul_px (-120646387/2500000000) (-384860017/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-92072727/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-491592229/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (86688869/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3166145471/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp105 rp106 h1 h2
  have hx6r : (10071479976525647141/409600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (10071479976525647141/409600000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3008897/524288) (3021439/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (5889/1024) (6271/524288) (by norm_num) hx6
  have hc6r : (1711114557/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4338789141/5000000000) := cos_encl2 _ (5889/1024) (isub (1711114557/2000000000) (4338789141/5000000000) (imul_nn (8616267339/10000000000) (538555233/625000000) pt43.1 hd6.1 (by norm_num)) (imul_nx (-30347277/5000000000) (30347277/5000000000) pt43.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2588722337/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4970948883/10000000000) := sin_encl2 _ (5889/1024) (iadd (-2588722337/5000000000) (-4970948883/10000000000) (imul_py (-5074378271/10000000000) (-2537007643/5000000000) pt43.2 hd6.1 (by norm_num)) (imul_px (-103066403/10000000000) (103066403/10000000000) pt43.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1711114557/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4338789141/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2588722337/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4970948883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (312276171/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3257221061/10000000000) := imul_nn (312276171/1000000000) (3257221061/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-971704391/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-226797919/1250000000) := imul_px (-971704391/5000000000) (-226797919/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (55050861/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (86425901/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (415317513/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1351762119/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp107 rp108 h1 h2
  have hx7r : (10937960947834664359/409600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (10937960947834664359/409600000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1647359/1048576) (1674497/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (811/512) (13569/1048576) (by norm_num) hx7
  have hc7r : (-10450779/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1236401/5000000000) := cos_encl2 _ (811/512) (isub (-10450779/400000000) (-1236401/5000000000) (imul_py (-6593833/500000000) (-131865617/10000000000) pt44.1 hd7.1 (by norm_num)) (imul_px (-25878563/2000000000) (25878563/2000000000) pt44.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9996586653/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (156263077/156250000) := sin_encl2 _ (811/512) (iadd (9996586653/10000000000) (156263077/156250000) (imul_nn (9998293191/10000000000) (999913039/1000000000) pt44.2 hd7.1 (by norm_num)) (imul_nx (-853269/5000000000) (853269/5000000000) pt44.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-10450779/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1236401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9996586653/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (156263077/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-9014173/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-827601/10000000000) := imul_px (-9014173/1000000000) (-827601/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (33456763/100000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1725216343/5000000000) := imul_nn (33456763/100000000) (1725216343/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (211189271/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2764801231/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2088155663/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (960438961/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp109 rp110 h1 h2
  have hx8r : (11688540905777102521/409600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (11688540905777102521/409600000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (223067/65536) (224869/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (6999/2048) (901/65536) (by norm_num) hx8
  have hc8r : (-4829643769/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2395869459/2500000000) := cos_encl2 _ (6999/2048) (isub (-4829643769/5000000000) (-2395869459/2500000000) (imul_py (-9621837349/10000000000) (-384837121/400000000) pt45.1 hd8.1 (by norm_num)) (imul_nx (-37450189/10000000000) (37450189/10000000000) pt45.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1428147751/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2591472773/10000000000) := sin_encl2 _ (6999/2048) (iadd (-1428147751/5000000000) (-2591472773/10000000000) (imul_py (-340501607/1250000000) (-2723755419/10000000000) pt45.2 hd8.1 (by norm_num)) (imul_nx (-66141323/5000000000) (66141323/5000000000) pt45.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4829643769/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2395869459/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1428147751/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2591472773/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1548951917/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1487663977/5000000000) := imul_px (-1548951917/5000000000) (-1487663977/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-229016083/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-402279919/5000000000) := imul_px (-229016083/2500000000) (-402279919/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-246502781/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-210526723/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1630123497/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3997634967/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp111 rp112 h1 h2
  have hx9r : (3087649837300407841/102400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15453080452411901663/512000000000000000) := imul_nn (3087649837300407841/102400000000000000) (15453080452411901663/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2631971/524288) (2647261/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10311/2048) (7645/524288) (by norm_num) hx9
  have hc9r : (3028644079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (826399991/2500000000) := cos_encl2 _ (10311/2048) (isub (3028644079/10000000000) (826399991/2500000000) (imul_nn (3166953659/10000000000) (197955649/625000000) pt46.1 hd9.1 (by norm_num)) (imul_nx (-6915479/500000000) (6915479/500000000) pt46.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4765672509/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9437967791/10000000000) := sin_encl2 _ (10311/2048) (iadd (-4765672509/5000000000) (-9437967791/10000000000) (imul_py (-4742580301/5000000000) (-9484152207/10000000000) pt46.2 hd9.1 (by norm_num)) (imul_px (-1443263/312500000) (1443263/312500000) pt46.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3028644079/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (826399991/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4765672509/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9437967791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (880007899/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (994029207/10000000000) := imul_nn (880007899/10000000000) (994029207/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-358272153/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2742311739/10000000000) := imul_px (-358272153/1250000000) (-2742311739/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-4240129/400000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (195875621/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (39406977/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (313830807/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp113 rp114 h1 h2
  have hx10r : (1294283080771427131/40960000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8097040479516699477/256000000000000000) := imul_nn (1294283080771427131/40960000000000000) (8097040479516699477/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (191221/1048576) (223499/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (405/2048) (16139/1048576) (by norm_num) hx10
  have hc10r : (4886851483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1967068471/2000000000) := cos_encl2 _ (405/2048) (isub (4886851483/5000000000) (1967068471/2000000000) (imul_nn (612746373/625000000) (9805103353/10000000000) pt47.1 hd10.1 (by norm_num)) (imul_px (-15119501/5000000000) (15119501/5000000000) pt47.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (906764307/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2115588877/10000000000) := sin_encl2 _ (405/2048) (iadd (906764307/5000000000) (2115588877/10000000000) (imul_nn (196444239/1000000000) (1964675101/10000000000) pt47.2 hd10.1 (by norm_num)) (imul_px (-9432111/625000000) (9432111/625000000) pt47.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4886851483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1967068471/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (906764307/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2115588877/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (669112099/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (697998847/2500000000) := imul_nn (669112099/2500000000) (697998847/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (15519373/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (600560121/10000000000) := imul_nn (15519373/312500000) (600560121/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2570445171/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (223468617/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (445344853/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1855883349/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp115 rp116 h1 h2
  have hx11r : (6739284664197188257/204800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16864397453597216679/512000000000000000) := imul_nn (6739284664197188257/204800000000000000) (16864397453597216679/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1562733/1048576) (1596307/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3085/2048) (16787/1048576) (by norm_num) hx11
  have hc11r : (96839433/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (401900789/5000000000) := cos_encl2 _ (3085/2048) (isub (96839433/2000000000) (401900789/5000000000) (imul_nn (80494763/1250000000) (644040639/10000000000) pt48.1 hd11.1 (by norm_num)) (imul_px (-159760939/10000000000) (159760939/10000000000) pt48.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4983824769/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497387423/2500000000) := sin_encl2 _ (3085/2048) (iadd (4983824769/5000000000) (2497387423/2500000000) (imul_nn (4988980099/5000000000) (1247404879/1250000000) pt48.2 hd11.1 (by norm_num)) (imul_px (-515533/500000000) (515533/500000000) pt48.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (96839433/2000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (401900789/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4983824769/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2497387423/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (62836017/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (216589517/10000000000) := imul_nn (62836017/5000000000) (216589517/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1293537931/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2691748559/10000000000) := imul_nn (1293537931/5000000000) (2691748559/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (539223441/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3792087389/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (54340087/156250000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1136907977/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp117 rp118 h1 h2
  have hx12r : (13967660278453081123/409600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17476348467965284469/512000000000000000) := imul_nn (13967660278453081123/409600000000000000) (17476348467965284469/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1407593/524288) (1424791/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (1383/512) (8599/524288) (by norm_num) hx12
  have hc12r : (-364625823/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8974584903/10000000000) := cos_encl2 _ (1383/512) (isub (-364625823/400000000) (-8974584903/10000000000) (imul_py (-904572357/1000000000) (-2261126727/2500000000) pt49.1 hd12.1 (by norm_num)) (imul_px (-13984401/2000000000) (13984401/2000000000) pt49.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1028566581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4411562819/10000000000) := sin_encl2 _ (1383/512) (iadd (1028566581/2500000000) (4411562819/10000000000) (imul_nn (1065656967/2500000000) (170528051/400000000) pt49.2 hd12.1 (by norm_num)) (imul_nx (-18545193/1250000000) (18545193/1250000000) pt49.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-364625823/400000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8974584903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1028566581/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4411562819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-234212677/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2218067089/10000000000) := imul_px (-234212677/1000000000) (-2218067089/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (508420101/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (566742053/5000000000) := imul_nn (508420101/5000000000) (566742053/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (70798087/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (15740203/100000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (449460577/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2840558007/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp119 rp120 h1 h2
  have hx13r : (14417580338286026979/409600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1803928883103327019/51200000000000000) := imul_nn (14417580338286026979/409600000000000000) (1803928883103327019/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3967015/1048576) (4002777/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7783/2048) (17881/1048576) (by norm_num) hx13
  have hc13r : (-8012261727/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7802356949/10000000000) := cos_encl2 _ (7783/2048) (isub (-8012261727/10000000000) (-7802356949/10000000000) (imul_py (-1976971057/2500000000) (-494170903/625000000) pt50.1 hd13.1 (by norm_num)) (imul_nx (-104377499/10000000000) (104377499/10000000000) pt50.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3127873161/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-748144449/1250000000) := sin_encl2 _ (7783/2048) (iadd (-3127873161/5000000000) (-748144449/1250000000) (imul_py (-95638999/156250000) (-3060002989/5000000000) pt50.2 hd13.1 (by norm_num)) (imul_nx (-67425193/5000000000) (67425193/5000000000) pt50.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8012261727/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7802356949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3127873161/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-748144449/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-985229977/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1843454587/10000000000) := imul_px (-985229977/5000000000) (-1843454587/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-30769583/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1414106353/10000000000) := imul_px (-30769583/200000000) (-1414106353/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1616469519/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-269434287/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (147806331/500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4267009661/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (47151/4000000) (732462751/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (20283676429/5000000000) (58613044817/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-12807989701/5000000000) (-23964909631/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3767312739/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (35380597937/10000000000) := iadd (3767312739/2500000000) (35380597937/10000000000) (iadd (20342615179/5000000000) (3709094223/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11102177859/5000000000) (-1848742831/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-1933488753/10000000000) (-323326349/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (-400004579/200000000) (-18383382589/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-2527667733/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (18236232041/10000000000) := isub (-2527667733/10000000000) (18236232041/10000000000) (isub (-10455525161/5000000000) (-1763996909/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (806511381/10000000000) (892864667/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-10566527209/5000000000) (-2425748233/1250000000) hT hi13 (by norm_num)
  have hY := iadd (-20326543037/10000000000) (-18513121197/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-13533442243/5000000000) (-12648996867/5000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (618671529/10000000000) (139424673/2000000000) hM hi13 (by norm_num)
  have hYI := isub (-27764007851/10000000000) (-25916665263/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-944707965851/5000000000) (-94281976819/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (6432723999/5000000000) (17170410157/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (86902271319/2500000000) (372301842987/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-2641631803/10000000000) (-909655587/5000000000) hwi hi13 (by norm_num)
  have hZ := iadd (344967453473/10000000000) (370482531813/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3383360561/10000000000) (-4632201/19531250) hwi hr13 (by norm_num)
  have g4 := imul_nx (133324742393/5000000000) (290682701661/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-147033031111/5000000000) (-134510585849/5000000000) g3 g4 (by norm_num)
  have hPR2 : (26537141383/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (47918757481/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8545626037/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (30393741277/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (26537141383/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8545626037/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (35/64) (9/16) (7033/512) (2063015/8388608) (26537141383/10000000000) (8545626037/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (28159/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (28159/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp124 rp125 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9759165728706262303/1024000000000000000) := imul_nn (2437452060435772731/256000000000000000) (9759165728706262303/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1697697/524288) (1702495/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6641/2048) (2399/524288) (by norm_num) hx2
  have hc2r : (-1244196489/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4972116461/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244196489/1250000000) (-4972116461/5000000000) (imul_py (-4974477247/5000000000) (-497442517/500000000) pt123.1 hd2.1 (by norm_num)) (imul_nx (-2308709/5000000000) (2308709/5000000000) pt123.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1054634469/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-192715291/2000000000) := sin_encl2 _ (6641/2048) (iadd (-1054634469/10000000000) (-192715291/2000000000) (imul_py (-201822149/2000000000) (-1009100179/10000000000) pt123.2 hd2.1 (by norm_num)) (imul_nx (-11380931/2500000000) (11380931/2500000000) pt123.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1244196489/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4972116461/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1054634469/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-192715291/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-439889991/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6955888629/10000000000) := imul_px (-439889991/625000000) (-6955888629/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-745739361/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-674011817/10000000000) := imul_px (-745739361/10000000000) (-674011817/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (185110009/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3044111371/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-745739361/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-674011817/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp127 rp128 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30935823436630342841/2048000000000000000) := imul_nn (3863270113098131437/256000000000000000) (30935823436630342841/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323545/524288) (1331175/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5185/2048) (3815/524288) (by norm_num) hx3
  have hc3r : (-4119495281/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8155421113/10000000000) := cos_encl2 _ (5185/2048) (isub (-4119495281/5000000000) (-8155421113/10000000000) (imul_py (-4098657173/5000000000) (-8197097329/10000000000) pt126.1 hd3.1 (by norm_num)) (imul_px (-5209527/1250000000) (5209527/1250000000) pt126.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (566768123/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5787128953/10000000000) := sin_encl2 _ (5185/2048) (iadd (566768123/1000000000) (5787128953/10000000000) (imul_nn (1431832319/2500000000) (5727480907/10000000000) pt126.2 hd3.1 (by norm_num)) (imul_nx (-29824023/5000000000) (29824023/5000000000) pt126.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4119495281/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8155421113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (566768123/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5787128953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4756784807/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4628397341/10000000000) := imul_px (-4756784807/10000000000) (-4628397341/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (804136303/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1670600717/5000000000) := imul_nn (804136303/2500000000) (1670600717/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1795024663/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-158428597/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2470805851/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2667189617/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp130 rp131 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1951833145740002201/102400000000000000) := imul_nn (4874904120874815807/256000000000000000) (1951833145740002201/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (12647/65536) (13849/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (207/1024) (601/65536) (by norm_num) hx4
  have hc4r : (1955510171/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907393483/5000000000) := cos_encl2 _ (207/1024) (isub (1955510171/2000000000) (4907393483/5000000000) (imul_nn (153061921/156250000) (9796374877/10000000000) pt129.1 hd4.1 (by norm_num)) (imul_px (-18412089/10000000000) (18412089/10000000000) pt129.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917822427/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2097582797/10000000000) := sin_encl2 _ (207/1024) (iadd (1917822427/10000000000) (2097582797/10000000000) (imul_nn (2007660399/10000000000) (80309793/400000000) pt129.2 hd4.1 (by norm_num)) (imul_px (-22459493/2500000000) (22459493/2500000000) pt129.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1955510171/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4907393483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917822427/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2097582797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (956803527/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2453697327/5000000000) := imul_nn (956803527/2000000000) (2453697327/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (187672689/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1048791649/10000000000) := imul_nn (187672689/2000000000) (1048791649/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (747248243/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (830777171/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (213073081/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1857990633/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp133 rp134 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4532016217625688341/204800000000000000) := imul_nn (11319176838142463511/512000000000000000) (4532016217625688341/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (106765/32768) (107475/32768) hx5r (by norm_num)
  have hd5 := dtrig _ (6695/2048) (355/32768) (by norm_num) hx5
  have hc5r : (-2483165563/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9904539589/10000000000) := cos_encl2 _ (6695/2048) (isub (-2483165563/2500000000) (-9904539589/10000000000) (imul_py (-4959445983/5000000000) (-79346479/80000000) pt132.1 hd5.1 (by norm_num)) (imul_nx (-6885143/5000000000) (6885143/5000000000) pt132.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-344628559/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-232704449/2000000000) := sin_encl2 _ (6695/2048) (iadd (-344628559/2500000000) (-232704449/2000000000) (imul_py (-1271055537/10000000000) (-79436309/625000000) pt132.2 hd5.1 (by norm_num)) (imul_nx (-107458699/10000000000) (107458699/10000000000) pt132.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2483165563/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9904539589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-344628559/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-232704449/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2221011661/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4319442979/10000000000) := imul_px (-2221011661/5000000000) (-4319442979/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-154122637/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-507420657/10000000000) := imul_px (-154122637/2500000000) (-507420657/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-29060607/200000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-199266859/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (698169687/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3208560609/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp136 rp137 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10090830978803572451/409600000000000000) := imul_nn (12601444347074341993/512000000000000000) (10090830978803572451/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1510621/262144) (1516835/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5913/1024) (3107/262144) (by norm_num) hx6
  have hc6r : (4337545329/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8791169903/10000000000) := cos_encl2 _ (5913/1024) (isub (4337545329/5000000000) (8791169903/10000000000) (imul_nn (873282357/1000000000) (8733436991/10000000000) pt135.1 hd6.1 (by norm_num)) (imul_nx (-3608307/625000000) (3608307/625000000) pt135.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4974555897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4767191753/10000000000) := sin_encl2 _ (5913/1024) (iadd (-4974555897/10000000000) (-4767191753/10000000000) (imul_py (-1217761223/2500000000) (-2435351379/5000000000) pt135.2 hd6.1 (by norm_num)) (imul_px (-20702201/2000000000) (20702201/2000000000) pt135.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4337545329/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8791169903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4974555897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4767191753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (860953399/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3588981263/10000000000) := imul_nn (860953399/2500000000) (3588981263/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-126928413/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-473116663/2500000000) := imul_px (-126928413/625000000) (-473116663/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (995391623/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (324080871/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (38091207/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1316093957/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp139 rp140 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13698720971818412109/512000000000000000) := imul_nn (13685586078299447507/512000000000000000) (13698720971818412109/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (209311/131072) (212705/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3297/2048) (1697/131072) (by norm_num) hx7
  have hc7r : (-103988443/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65291351/2500000000) := cos_encl2 _ (3297/2048) (isub (-103988443/2000000000) (-65291351/2500000000) (imul_py (-195285089/5000000000) (-390537441/10000000000) pt138.1 hd7.1 (by norm_num)) (imul_px (-129372037/10000000000) (129372037/10000000000) pt138.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4993237797/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9997426581/10000000000) := sin_encl2 _ (3297/2048) (iadd (4993237797/5000000000) (9997426581/10000000000) (imul_nn (9991532339/10000000000) (2498092459/2500000000) pt138.2 hd7.1 (by norm_num)) (imul_nx (-1011349/2000000000) (1011349/2000000000) pt138.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-103988443/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-65291351/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4993237797/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9997426581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-2456497/125000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-95755077/10000000000) := imul_px (-2456497/125000000) (-95755077/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3661494701/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3778673497/10000000000) := imul_nn (3661494701/10000000000) (3778673497/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (897131743/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2496891891/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4423318841/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2547383727/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp142 rp143 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58554994372187591593/2048000000000000000) := imul_nn (14624712362627710733/512000000000000000) (58554994372187591593/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1798873/524288) (1813287/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7055/2048) (7207/524288) (by norm_num) hx8
  have hc8r : (-2396203061/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1900363251/2000000000) := cos_encl2 _ (7055/2048) (isub (-2396203061/2500000000) (-1900363251/2000000000) (imul_py (-9543765097/10000000000) (-4771431701/5000000000) pt141.1 hd8.1 (by norm_num)) (imul_nx (-41047147/10000000000) (41047147/10000000000) pt141.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-779312499/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356823211/1250000000) := sin_encl2 _ (7055/2048) (iadd (-779312499/2500000000) (-356823211/1250000000) (imul_py (-373257363/1250000000) (-149288839/500000000) pt141.2 hd8.1 (by norm_num)) (imul_nx (-32797773/2500000000) (32797773/2500000000) pt141.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2396203061/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1900363251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-779312499/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-356823211/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1694372119/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-813000261/2500000000) := imul_px (-1694372119/5000000000) (-813000261/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-17220543/156250000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-488491641/5000000000) := imul_px (-17220543/156250000) (-488491641/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-99655047/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-755109153/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3321204089/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1029446043/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp145 rp146 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61871646873235708649/2048000000000000000) := imul_nn (3863270113099763093/128000000000000000) (61871646873235708649/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1323545/262144) (1331175/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5185/1024) (3815/262144) (by norm_num) hx9
  have hc9r : (3302175081/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3575845711/10000000000) := cos_encl2 _ (5185/1024) (isub (3302175081/10000000000) (3575845711/10000000000) (imul_nn (3438828297/10000000000) (687838499/2000000000) pt144.1 hd9.1 (by norm_num)) (imul_nx (-4270413/312500000) (4270413/312500000) pt144.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9440043089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4669473553/5000000000) := sin_encl2 _ (5185/1024) (iadd (-9440043089/10000000000) (-4669473553/5000000000) (imul_py (-9389992279/10000000000) (-2347249479/2500000000) pt144.2 hd9.1 (by norm_num)) (imul_px (-5005081/1000000000) (5005081/1000000000) pt144.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3302175081/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3575845711/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9440043089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4669473553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (132947027/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1191949139/10000000000) := imul_nn (132947027/1250000000) (1191949139/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-3146682531/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-751980269/2500000000) := imul_px (-3146682531/10000000000) (-751980269/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-66363067/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (218419993/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (87260779/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (138732887/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp148 rp149 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32419246816822229571/1024000000000000000) := imul_nn (1619408095902054263/51200000000000000) (32419246816822229571/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (255745/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (117/512) (16129/1048576) (by norm_num) hx10
  have hc10r : (303251259/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9774881991/10000000000) := cos_encl2 _ (117/512) (isub (303251259/312500000) (9774881991/10000000000) (imul_nn (1947777003/2000000000) (608752329/625000000) pt147.1 hd10.1 (by norm_num)) (imul_px (-34844727/10000000000) (34844727/10000000000) pt147.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2115232447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1207569651/5000000000) := sin_encl2 _ (117/512) (iadd (2115232447/10000000000) (1207569651/5000000000) (imul_nn (56626297/250000000) (2265319869/10000000000) pt147.2 hd10.1 (by norm_num)) (imul_px (-149819433/10000000000) (149819433/10000000000) pt147.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (303251259/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9774881991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2115232447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1207569651/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2960243089/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3091090531/10000000000) := imul_nn (2960243089/10000000000) (3091090531/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (322628619/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (763734461/10000000000) := imul_nn (322628619/5000000000) (763734461/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2429338553/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3527930517/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (204944699/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1873597557/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp151 rp152 h1 h2
  have hx11r : (8432198726792176661/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67522332986754446817/2048000000000000000) := imul_nn (8432198726792176661/256000000000000000) (67522332986754446817/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1596145/1048576) (1629455/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1575/1024) (16655/1048576) (by norm_num) hx11
  have hc11r : (84127409/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30362191/625000000) := cos_encl2 _ (1575/1024) (isub (84127409/5000000000) (30362191/625000000) (imul_nn (327004309/10000000000) (65409113/2000000000) pt150.1 hd11.1 (by norm_num)) (imul_px (-158749491/10000000000) (158749491/10000000000) pt150.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9988195273/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999845241/10000000000) := sin_encl2 _ (1575/1024) (iadd (9988195273/10000000000) (9999845241/10000000000) (imul_nn (2498347471/2500000000) (999465063/1000000000) pt150.2 hd11.1 (by norm_num)) (imul_px (-5194611/10000000000) (5194611/10000000000) pt150.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (84127409/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (30362191/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9988195273/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9999845241/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (9773029/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (7323639/500000000) := imul_nn (9773029/2000000000) (7323639/500000000) hp11 hc11 (by norm_num)
  have hi11 : (1450403079/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (753767001/2500000000) := imul_nn (1450403079/5000000000) (753767001/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1239101849/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3674403297/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1860292477/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4888665561/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp154 rp155 h1 h2
  have hx12r : (17476348467952414079/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (69972486351405437987/2048000000000000000) := imul_nn (17476348467952414079/512000000000000000) (69972486351405437987/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1424721/524288) (1441967/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5599/2048) (8623/524288) (by norm_num) hx12
  have hc12r : (-9245541783/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56961709/62500000) := cos_encl2 _ (5599/2048) (isub (-9245541783/10000000000) (-56961709/62500000) (imul_py (-4590164223/5000000000) (-9179086777/10000000000) pt153.1 hd12.1 (by norm_num)) (imul_px (-65213337/10000000000) (65213337/10000000000) pt153.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (762703539/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4116032941/10000000000) := sin_encl2 _ (5599/2048) (iadd (762703539/2000000000) (4116032941/10000000000) (imul_nn (158580287/400000000) (3965043461/10000000000) pt153.2 hd12.1 (by norm_num)) (imul_nx (-3774737/250000000) (3774737/250000000) pt153.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9245541783/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-56961709/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (762703539/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4116032941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-333619953/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2530753773/10000000000) := imul_px (-333619953/1250000000) (-2530753773/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1058943199/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (594098539/5000000000) := imul_nn (1058943199/10000000000) (594098539/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-95377963/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (285912381/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4779528153/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6076862639/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp157 rp158 h1 h2
  have hx13r : (18039288831020392767/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7222640895678456637/204800000000000000) := imul_nn (18039288831020392767/512000000000000000) (7222640895678456637/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4002473/1048576) (4037975/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1963/512) (17751/1048576) (by norm_num) hx13
  have hc13r : (-3902641583/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7588041719/10000000000) := cos_encl2 _ (1963/512) (isub (-3902641583/5000000000) (-7588041719/10000000000) (imul_py (-769721391/1000000000) (-307844439/400000000) pt156.1 hd13.1 (by norm_num)) (imul_nx (-13508657/1250000000) (13508657/1250000000) pt156.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6514103271/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6252581303/10000000000) := sin_encl2 _ (1963/512) (iadd (-6514103271/10000000000) (-6252581303/10000000000) (imul_py (-1276759931/2000000000) (-6382884919/10000000000) pt156.2 hd13.1 (by norm_num)) (imul_nx (-1017997/78125000) (1017997/78125000) pt156.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3902641583/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7588041719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6514103271/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6252581303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1082398607/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-505466547/2500000000) := imul_px (-1082398607/5000000000) (-505466547/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1806688151/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-333205409/2000000000) := imul_px (-1806688151/10000000000) (-333205409/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-117777657/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-109777083/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1486420001/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2205417797/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp160 rp161 h1 h2
  have hx14r : (232006127489718907/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9289151918082653021/256000000000000000) := imul_nn (232006127489718907/6400000000000000) (9289151918082653021/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5069893/1048576) (5106619/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (4969/1024) (18363/1048576) (by norm_num) hx14
  have hc14r : (1223296923/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1570323407/10000000000) := cos_encl2 _ (4969/1024) (isub (1223296923/10000000000) (1570323407/10000000000) (imul_nn (698351531/5000000000) (349229317/2500000000) pt159.1 hd14.1 (by norm_num)) (imul_nx (-173406139/10000000000) (173406139/10000000000) pt159.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9926413687/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9875968783/10000000000) := sin_encl2 _ (4969/1024) (iadd (-9926413687/10000000000) (-9875968783/10000000000) (imul_py (-4950975211/5000000000) (-618777003/625000000) pt159.2 hd14.1 (by norm_num)) (imul_px (-4892653/2000000000) (4892653/2000000000) pt159.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1223296923/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1570323407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9926413687/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9875968783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (313732429/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (419686811/10000000000) := imul_nn (313732429/10000000000) (419686811/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-66323677/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2532836977/10000000000) := imul_px (-66323677/250000000) (-2532836977/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2041820711/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-458529853/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (159946461/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1877998617/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp163 rp164 h1 h2
  have hx15r : (19045717064345238943/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (297874943800243381/8000000000000000) := imul_nn (19045717064345238943/512000000000000000) (297874943800243381/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3031819/524288) (3050741/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (1485/256) (9461/524288) (by norm_num) hx15
  have hc15r : (1754733043/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4471268373/5000000000) := cos_encl2 _ (1485/256) (isub (1754733043/2000000000) (4471268373/5000000000) (imul_nn (8857379789/10000000000) (2214705543/2500000000) pt162.1 hd15.1 (by norm_num)) (imul_nx (-41857287/5000000000) (41857287/5000000000) pt162.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-4798963471/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4478485707/10000000000) := sin_encl2 _ (1485/256) (iadd (-4798963471/10000000000) (-4478485707/10000000000) (imul_py (-289943891/625000000) (-2319173461/5000000000) pt162.2 hd15.1 (by norm_num)) (imul_px (-31972243/2000000000) (31972243/2000000000) pt162.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1754733043/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4471268373/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-4798963471/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4478485707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (271436839/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2308954369/10000000000) := imul_nn (271436839/1250000000) (2308954369/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-1239087743/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1108431629/10000000000) := imul_px (-1239087743/10000000000) (-1108431629/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (129674001/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (462606129/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-919194821/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (192391747/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp166 rp167 h1 h2
  have hx16r : (9749808241752887893/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19518331457393798871/512000000000000000) := imul_nn (9749808241752887893/256000000000000000) (19518331457393798871/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (12647/32768) (13849/32768) hx16r (by norm_num)
  have hd16 := dtrig _ (207/512) (601/32768) (by norm_num) hx16
  have hc16r : (4560048541/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9265940833/10000000000) := cos_encl2 _ (207/512) (isub (4560048541/5000000000) (9265940833/10000000000) (imul_nn (9192245771/10000000000) (574612009/625000000) pt165.1 hd16.1 (by norm_num)) (imul_px (-72148689/10000000000) (72148689/10000000000) pt165.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1882219307/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4102348127/10000000000) := sin_encl2 _ (207/512) (iadd (1882219307/5000000000) (4102348127/10000000000) (imul_nn (3933062549/10000000000) (122928881/312500000) pt165.2 hd16.1 (by norm_num)) (imul_px (-33724787/2000000000) (33724787/2000000000) pt165.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4560048541/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (9265940833/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1882219307/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4102348127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (2183357487/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2316486313/10000000000) := imul_nn (2183357487/10000000000) (2316486313/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (450604591/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1025587521/10000000000) := imul_nn (450604591/5000000000) (1025587521/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (36141117/156250000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4166910829/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-17985639/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1795154509/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-416691083/2000000000) (-1120374627/10000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-49458751/2000000000) (24682497959/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (2183357487/625000000) (2316486313/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (16301485311/5000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (3031295217/500000000) := iadd (16301485311/5000000000) (3031295217/500000000) (iadd (-233074917/1000000000) (5890530833/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15886279741/5000000000) (2291719571/400000000) hT hS16 (by norm_num)
  have f2 := imul_nx (-179515451/2000000000) (449641/500000000) hM hI16 (by norm_num)
  have f3 := icmul (450604591/312500000) (1025587521/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (7677083163/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (21885609809/5000000000) := isub (7677083163/5000000000) (21885609809/5000000000) (isub (15881783331/5000000000) (5819056653/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1158243157/10000000000) (-528781891/5000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (12379305033/10000000000) (14101327639/10000000000) hT hi16 (by norm_num)
  have hY := iadd (2805265469/2500000000) (13043763857/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5998262971/2000000000) (31850555707/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-512793761/10000000000) (-436523197/10000000000) hM hi16 (by norm_num)
  have hYI := isub (7606959513/2500000000) (8090837367/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1893068850041/10000000000) (-118080561161/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (4296722413/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-438526808069/10000000000) (-1611325483/39062500) hw hr16 (by norm_num)
  have g2 := imul_nn (0) (440666489/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-438526808069/10000000000) (-412058657159/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (995329867/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-1941507789/100000000) (-85132228747/5000000000) hw hi16 (by norm_num)
  have hZI := isub (85132228747/5000000000) (195146108767/10000000000) g3 g4 (by norm_num)
  have hPR2 : (237970949/100000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (52869234563/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (59285641/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (1848355411/625000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (237970949/100000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (59285641/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (1/2) (33/64) (28159/2048) (2097153/8388608) (237970949/100000000) (59285641/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28159/2048) ≤ t) (h4 : t ≤ (14093/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28159/2048) ≤ t ∧ t ≤ (14093/1024) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp124 rp125 h1 h2
  have hx2r : (9759165728680637613/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4884261607821916781/512000000000000000) := imul_nn (9759165728680637613/1024000000000000000) (4884261607821916781/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3404987/1048576) (3414853/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1665/512) (4933/1048576) (by norm_num) hx2
  have hc2r : (-2486086491/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9933873277/10000000000) := cos_encl2 _ (1665/512) (isub (-2486086491/2500000000) (-9933873277/10000000000) (imul_py (-1987832923/2000000000) (-4969527313/5000000000) pt168.1 hd2.1 (by norm_num)) (imul_nx (-5181349/10000000000) (5181349/10000000000) pt168.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1148124421/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13182439/125000000) := sin_encl2 _ (1665/512) (iadd (-1148124421/10000000000) (-13182439/125000000) (imul_py (-220273173/2000000000) (-275338419/2500000000) pt168.2 hd2.1 (by norm_num)) (imul_nx (-11689639/2500000000) (11689639/2500000000) pt168.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2486086491/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9933873277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1148124421/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-13182439/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1757929031/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1737160541/2500000000) := imul_px (-1757929031/2500000000) (-1737160541/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-202961689/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-737678437/10000000000) := imul_px (-202961689/2500000000) (-737678437/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (742070969/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (762839459/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-202961689/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-737678437/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp127 rp128 h1 h2
  have hx3r : (15467911718289532651/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15482742984212202907/1024000000000000000) := imul_nn (15467911718289532651/1024000000000000000) (15482742984212202907/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2662345/1048576) (2677815/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5215/2048) (7735/1048576) (by norm_num) hx3
  have hc3r : (-2080422499/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4119372887/5000000000) := cos_encl2 _ (5215/2048) (isub (-2080422499/2500000000) (-4119372887/5000000000) (imul_py (-828033053/1000000000) (-207002631/250000000) pt169.1 hd3.1 (by norm_num)) (imul_px (-20679733/5000000000) (20679733/5000000000) pt169.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5545559051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2833937073/5000000000) := sin_encl2 _ (5215/2048) (iadd (5545559051/10000000000) (2833937073/5000000000) (imul_nn (1401660081/2500000000) (5606792873/10000000000) pt169.2 hd3.1 (by norm_num)) (imul_nx (-61081273/10000000000) (61081273/10000000000) pt169.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2080422499/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4119372887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5545559051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2833937073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2402265681/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4675686087/10000000000) := imul_px (-2402265681/5000000000) (-4675686087/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3147237943/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3272349619/10000000000) := imul_nn (3147237943/10000000000) (3272349619/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-918123743/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1624328251/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2335391187/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1267335591/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp130 rp131 h1 h2
  have hx4r : (19518331457374369161/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (976852321563757627/51200000000000000) := imul_nn (19518331457374369161/1024000000000000000) (976852321563757627/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (55269/262144) (60187/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (451/2048) (2459/262144) (by norm_num) hx4
  have hc4r : (1217198217/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1955799153/2000000000) := cos_encl2 _ (451/2048) (isub (1217198217/1250000000) (1955799153/2000000000) (imul_nn (1951615217/2000000000) (1219813177/1250000000) pt170.1 hd4.1 (by norm_num)) (imul_px (-20490349/10000000000) (20490349/10000000000) pt170.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1046379313/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2275930941/10000000000) := sin_encl2 _ (451/2048) (iadd (1046379313/5000000000) (2275930941/10000000000) (imul_nn (2184296731/10000000000) (546098209/2500000000) pt170.2 hd4.1 (by norm_num)) (imul_px (-18307621/2000000000) (18307621/2000000000) pt170.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1217198217/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1955799153/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1046379313/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2275930941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4764463267/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4889499049/10000000000) := imul_nn (4764463267/10000000000) (4889499049/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1023957259/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (568982871/5000000000) := imul_nn (1023957259/10000000000) (568982871/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2928215781/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1632585399/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1679674223/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (918159231/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp133 rp134 h1 h2
  have hx5r : (45320162176205549553/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2268180849994631407/102400000000000000) := imul_nn (45320162176205549553/2048000000000000000) (2268180849994631407/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3438727/1048576) (3460985/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3369/1024) (11129/1048576) (by norm_num) hx5
  have hc5r : (-1238214747/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9873765999/10000000000) := cos_encl2 _ (3369/1024) (isub (-1238214747/1250000000) (-9873765999/10000000000) (imul_py (-1236252563/1250000000) (-9889463471/10000000000) pt171.1 hd5.1 (by norm_num)) (imul_nx (-245273/156250000) (245273/156250000) pt171.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1583985223/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1373967611/10000000000) := sin_encl2 _ (3369/1024) (iadd (-1583985223/10000000000) (-1373967611/10000000000) (imul_py (-1479018069/10000000000) (-295786953/2000000000) pt171.2 hd5.1 (by norm_num)) (imul_nx (-52483577/5000000000) (52483577/5000000000) pt171.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1238214747/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9873765999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1583985223/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1373967611/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4429973471/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4306022389/10000000000) := imul_px (-4429973471/10000000000) (-4306022389/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-354190001/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-299598719/5000000000) := imul_px (-354190001/5000000000) (-299598719/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-150175769/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1040851591/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (662742111/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1536719743/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp136 rp137 h1 h2
  have hx6r : (50454154893966500239/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5050253239968704377/204800000000000000) := imul_nn (50454154893966500239/2048000000000000000) (5050253239968704377/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6066867/1048576) (6092109/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5937/1024) (12621/1048576) (by norm_num) hx6
  have hc6r : (4394201227/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1780268587/2000000000) := cos_encl2 _ (5937/1024) (isub (4394201227/5000000000) (1780268587/2000000000) (imul_nn (552784521/625000000) (8845193053/10000000000) pt172.1 hd6.1 (by norm_num)) (imul_nx (-28074941/5000000000) (28074941/5000000000) pt172.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4771499497/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1139558591/2500000000) := sin_encl2 _ (5937/1024) (iadd (-4771499497/10000000000) (-1139558591/2500000000) (imul_py (-4665035891/10000000000) (-466469797/1000000000) pt172.2 hd6.1 (by norm_num)) (imul_px (-53231803/5000000000) (53231803/5000000000) pt172.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4394201227/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1780268587/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4771499497/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1139558591/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3488795801/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (363395923/1000000000) := imul_nn (3488795801/10000000000) (363395923/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1947957153/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1809515323/10000000000) := imul_px (-1947957153/10000000000) (-1809515323/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1987038111/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2593107639/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (703011291/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1263924163/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp139 rp140 h1 h2
  have hx7r : (54794883887222258261/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6855927932662270743/256000000000000000) := imul_nn (54794883887222258261/2048000000000000000) (6855927932662270743/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (850539/524288) (864149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3349/2048) (6805/524288) (by norm_num) hx7
  have hc7r : (-193413769/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514549751/10000000000) := cos_encl2 _ (3349/2048) (isub (-193413769/2500000000) (-514549751/10000000000) (imul_py (-644129543/10000000000) (-161018821/2500000000) pt173.1 hd7.1 (by norm_num)) (imul_px (-129525533/10000000000) (129525533/10000000000) pt173.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9970032219/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987593779/10000000000) := sin_encl2 _ (3349/2048) (iadd (9970032219/10000000000) (9987593779/10000000000) (imul_nn (77956193/78125000) (4989616647/5000000000) pt173.2 hd7.1 (by norm_num)) (imul_nx (-1672097/2000000000) (1672097/2000000000) pt173.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-193413769/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514549751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9970032219/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9987593779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-73103561/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-94328633/5000000000) := imul_px (-73103561/2500000000) (-94328633/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1827732907/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1887478523/5000000000) := imul_nn (1827732907/5000000000) (1887478523/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1694623867/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2404450373/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (871695421/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (5038881209/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp142 rp143 h1 h2
  have hx8r : (58554994372136173259/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29305569646906485611/1024000000000000000) := imul_nn (58554994372136173259/2048000000000000000) (29305569646906485611/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (453293/131072) (456915/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7111/2048) (1811/131072) (by norm_num) hx8
  have hc8r : (-4751702641/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4706403539/5000000000) := cos_encl2 _ (7111/2048) (isub (-4751702641/5000000000) (-4706403539/5000000000) (imul_py (-4729278801/5000000000) (-4728827379/5000000000) pt174.1 hd8.1 (by norm_num)) (imul_nx (-140149/31250000) (140149/31250000) pt174.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3376559789/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3114875329/10000000000) := sin_encl2 _ (7111/2048) (iadd (-3376559789/10000000000) (-3114875329/10000000000) (imul_py (-3245872473/10000000000) (-649112529/2000000000) pt174.2 hd8.1 (by norm_num)) (imul_nx (-32671829/2500000000) (32671829/2500000000) pt174.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4751702641/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4706403539/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3376559789/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3114875329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3359962519/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-805384403/2500000000) := imul_px (-3359962519/10000000000) (-805384403/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-238758929/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1066067533/10000000000) := imul_px (-238758929/2000000000) (-1066067533/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-416334663/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-817087239/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (158234123/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (993203419/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp145 rp146 h1 h2
  have hx9r : (15467911718296065539/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30965485968411905323/1024000000000000000) := imul_nn (15467911718296065539/512000000000000000) (30965485968411905323/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2662111/524288) (2677537/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10429/2048) (7713/524288) (by norm_num) hx9
  have hc9r : (3571214169/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1922432773/5000000000) := cos_encl2 _ (10429/2048) (isub (3571214169/10000000000) (1922432773/5000000000) (imul_nn (1853919609/5000000000) (3708240497/10000000000) pt175.1 hd9.1 (by norm_num)) (imul_nx (-136625049/10000000000) (136625049/10000000000) pt175.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9341584747/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4615736551/5000000000) := sin_encl2 _ (10429/2048) (iadd (-9341584747/10000000000) (-4615736551/5000000000) (imul_py (-9287031411/10000000000) (-4643013219/5000000000) pt175.2 hd9.1 (by norm_num)) (imul_px (-6819167/1250000000) (6819167/1250000000) pt175.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3571214169/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1922432773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9341584747/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4615736551/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (46009171/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (64081123/500000000) := imul_nn (46009171/400000000) (64081123/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-778465767/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2973305469/10000000000) := imul_px (-778465767/2500000000) (-2973305469/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-515109377/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (464535221/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (794053/156250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (999508207/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp148 rp149 h1 h2
  have hx10r : (6483849363359298449/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16225165857788830617/512000000000000000) := imul_nn (6483849363359298449/204800000000000000) (16225165857788830617/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (127659/524288) (143701/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (265/1024) (8021/524288) (by norm_num) hx10
  have hc10r : (1925344637/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (970615707/1000000000) := cos_encl2 _ (265/1024) (isub (1925344637/2000000000) (970615707/1000000000) (imul_nn (386634979/400000000) (483350289/500000000) pt176.1 hd10.1 (by norm_num)) (imul_px (-3915129/1000000000) (3915129/1000000000) pt176.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (482181553/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2706995267/10000000000) := sin_encl2 _ (265/1024) (iadd (482181553/2000000000) (2706995267/10000000000) (imul_nn (2558801773/10000000000) (2559101259/10000000000) pt176.2 hd10.1 (by norm_num)) (imul_px (-18486751/1250000000) (18486751/1250000000) pt176.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1925344637/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (970615707/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (482181553/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2706995267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2936657303/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3069357793/10000000000) := imul_nn (2936657303/10000000000) (3069357793/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (735453773/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (107003433/1250000000) := imul_nn (735453773/10000000000) (107003433/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1210773963/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1766946507/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (157254633/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1855535671/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp151 rp152 h1 h2
  have hx11r : (33761166493351472003/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33793538079560013459/1024000000000000000) := imul_nn (33761166493351472003/1024000000000000000) (33793538079560013459/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (407361/262144) (415679/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (3215/2048) (4159/262144) (by norm_num) hx11
  have hc11r : (-148933331/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (21046783/1250000000) := cos_encl2 _ (3215/2048) (isub (-148933331/10000000000) (21046783/1250000000) (imul_nn (4859927/5000000000) (9721079/10000000000) pt177.1 hd11.1 (by norm_num)) (imul_px (-31730637/2000000000) (31730637/2000000000) pt177.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9998582503/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000029901/2000000000) := sin_encl2 _ (3215/2048) (iadd (9998582503/10000000000) (2000029901/2000000000) (imul_nn (2499684183/2500000000) (2499998819/2500000000) pt177.2 hd11.1 (by norm_num)) (imul_px (-154229/10000000000) (154229/10000000000) pt177.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-148933331/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (21046783/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9998582503/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000029901/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-11226277/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (12691693/2500000000) := imul_px (-11226277/2500000000) (12691693/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1451911427/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (3015159743/10000000000) := imul_nn (1451911427/5000000000) (3015159743/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1188321409/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1792329893/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3690096019/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2435347707/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp154 rp155 h1 h2
  have hx12r : (69972486351353907017/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35019789415474869049/1024000000000000000) := imul_nn (69972486351353907017/2048000000000000000) (35019789415474869049/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2883699/1048576) (2918285/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2833/1024) (17293/1048576) (by norm_num) hx12
  have hc12r : (-4682756373/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9243439539/10000000000) := cos_encl2 _ (2833/1024) (isub (-4682756373/5000000000) (-9243439539/10000000000) (imul_py (-186102177/200000000) (-1860768687/2000000000) pt178.1 hd12.1 (by norm_num)) (imul_px (-7550487/1250000000) (7550487/1250000000) pt178.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (109646421/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (152644049/400000000) := sin_encl2 _ (2833/1024) (iadd (109646421/312500000) (152644049/400000000) (imul_nn (228884019/625000000) (3662642393/10000000000) pt178.2 hd12.1 (by norm_num)) (imul_nx (-9591177/625000000) (9591177/625000000) pt178.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4682756373/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9243439539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (109646421/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (152644049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2703592279/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1283365939/5000000000) := imul_px (-2703592279/10000000000) (-1283365939/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (974296939/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (550807099/5000000000) := imul_nn (974296939/10000000000) (550807099/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-326949461/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (254481977/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2332196479/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1493077403/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp157 rp158 h1 h2
  have hx13r : (72226408956733007241/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3614783129471802599/102400000000000000) := imul_nn (72226408956733007241/2048000000000000000) (3614783129471802599/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (504713/131072) (509175/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7921/2048) (2231/131072) (by norm_num) hx13
  have hc13r : (-1897704657/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7363712589/10000000000) := cos_encl2 _ (7921/2048) (isub (-1897704657/2500000000) (-7363712589/10000000000) (imul_py (-1869451807/2500000000) (-7476723989/10000000000) pt179.1 hd13.1 (by norm_num)) (imul_nx (-565057/50000000) (565057/50000000) pt179.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6766738837/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25434433/39062500) := sin_encl2 _ (7921/2048) (iadd (-6766738837/10000000000) (-25434433/39062500) (imul_py (-331972887/500000000) (-1327699189/2000000000) pt179.2 hd13.1 (by norm_num)) (imul_nx (-127281097/10000000000) (127281097/10000000000) pt179.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1897704657/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7363712589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6766738837/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-25434433/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-2105315421/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1962092731/10000000000) := imul_px (-2105315421/10000000000) (-1962092731/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-117297293/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-86747053/500000000) := imul_px (-117297293/625000000) (-86747053/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1216132441/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-944164823/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (278763627/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (529671069/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp160 rp161 h1 h2
  have hx14r : (928915191807620461/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4649029368285053767/128000000000000000) := imul_nn (928915191807620461/25600000000000000) (4649029368285053767/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5106347/1048576) (5142869/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10009/2048) (18261/1048576) (by norm_num) hx14
  have hc14r : (783764897/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1910785747/10000000000) := cos_encl2 _ (10009/2048) (isub (783764897/5000000000) (1910785747/10000000000) (imul_nn (347805179/2000000000) (869644823/5000000000) pt180.1 hd14.1 (by norm_num)) (imul_nx (-171496101/10000000000) (171496101/10000000000) pt180.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4938935913/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-613487431/625000000) := sin_encl2 _ (10009/2048) (iadd (-4938935913/5000000000) (-613487431/625000000) (imul_py (-1969516403/2000000000) (-9846088707/10000000000) pt180.2 hd14.1 (by norm_num)) (imul_px (-30289811/10000000000) (30289811/10000000000) pt180.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (783764897/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1910785747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4938935913/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-613487431/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (80403199/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (510679247/10000000000) := imul_nn (80403199/2000000000) (510679247/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-527994743/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-314675691/1250000000) := imul_px (-527994743/2000000000) (-314675691/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-2030248887/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-54185697/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (29532511/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (107497689/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp163 rp164 h1 h2
  have hx15r : (76255985612810690089/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149080279234945487/4000000000000000) := imul_nn (76255985612810690089/2048000000000000000) (149080279234945487/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3050537/524288) (3069399/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (11953/2048) (9431/524288) (by norm_num) hx15
  have hc15r : (2234835593/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9096235877/10000000000) := cos_encl2 _ (11953/2048) (isub (2234835593/2500000000) (9096235877/10000000000) (imul_nn (9017059581/10000000000) (2254629667/2500000000) pt181.1 hd15.1 (by norm_num)) (imul_nx (-77717209/10000000000) (77717209/10000000000) pt181.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1120670191/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25984549/62500000) := sin_encl2 _ (11953/2048) (iadd (-1120670191/2500000000) (-25984549/62500000) (imul_py (-4320453801/10000000000) (-4319754803/10000000000) pt181.2 hd15.1 (by norm_num)) (imul_px (-162226963/10000000000) (162226963/10000000000) pt181.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2234835593/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9096235877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1120670191/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-25984549/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1106250023/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (293579917/1250000000) := imul_nn (1106250023/5000000000) (293579917/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-1157423853/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1028994097/10000000000) := imul_px (-1157423853/10000000000) (-1028994097/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (182251159/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (11969711/62500000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-504880649/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (690968927/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp166 rp167 h1 h2
  have hx16r : (39036662914761775939/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9768523215634461717/256000000000000000) := imul_nn (39036662914761775939/1024000000000000000) (9768523215634461717/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (221577/524288) (240759/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (903/2048) (9591/524288) (by norm_num) hx16
  have hc16r : (896401899/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4560836729/5000000000) := cos_encl2 _ (903/2048) (isub (896401899/1000000000) (4560836729/5000000000) (imul_nn (4521044809/5000000000) (904360283/1000000000) pt182.1 hd16.1 (by norm_num)) (imul_px (-19517657/2500000000) (19517657/2500000000) pt182.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2050773017/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4433136263/10000000000) := sin_encl2 _ (903/2048) (iadd (2050773017/5000000000) (4433136263/10000000000) (imul_nn (533373013/1250000000) (4267698193/10000000000) pt182.2 hd16.1 (by norm_num)) (imul_px (-16543807/1000000000) (16543807/1000000000) pt182.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (896401899/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4560836729/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2050773017/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4433136263/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (429198457/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (570104863/2500000000) := imul_nn (429198457/2000000000) (570104863/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (981912929/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (221656919/2000000000) := imul_nn (981912929/10000000000) (221656919/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (582060861/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1048893303/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-27848369/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (899626761/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp184 rp185 h1 h2
  have hx17r : (19945113638813129221/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (39928475657796865323/1024000000000000000) := imul_nn (19945113638813129221/512000000000000000) (39928475657796865323/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (329301/262144) (339115/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (2611/2048) (4907/262144) (by norm_num) hx17
  have hc17r : (2736387741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3095003373/10000000000) := cos_encl2 _ (2611/2048) (isub (2736387741/10000000000) (3095003373/10000000000) (imul_nn (1457720063/5000000000) (728987747/2500000000) pt183.1 hd17.1 (by norm_num)) (imul_px (-35810477/2000000000) (35810477/2000000000) pt183.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (38036639/40000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1924000261/2000000000) := sin_encl2 _ (2611/2048) (iadd (38036639/40000000) (1924000261/2000000000) (imul_nn (9563742619/10000000000) (2391354609/2500000000) pt183.2 hd17.1 (by norm_num)) (imul_px (-54582869/10000000000) (54582869/10000000000) pt183.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (2736387741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (3095003373/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (38036639/40000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1924000261/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (317465903/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (750649027/10000000000) := imul_nn (317465903/5000000000) (750649027/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2206437299/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (291649303/1250000000) := imul_nn (2206437299/10000000000) (291649303/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (11852701/40000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4946222239/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (217858893/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2066223973/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-30913889/125000000) (-1435288011/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (29954534023/10000000000) (7109202747/1250000000) hT hI17 (by norm_num)
  have e3 := icmul (5396920351/5000000000) (12761033459/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (7655052721/2000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (266403779/39062500) := iadd (7655052721/2000000000) (266403779/39062500) (iadd (27481422903/10000000000) (11087666793/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5092776603/1250000000) (8509168703/1250000000) hT hS17 (by norm_num)
  have f2 := imul_py (-2066223973/10000000000) (-263813503/2500000000) hM hI17 (by norm_num)
  have f3 := icmul (37509434083/10000000000) (4958038151/1250000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (533290407/2500000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (16315069757/5000000000) := isub (533290407/2500000000) (16315069757/5000000000) (isub (10449366709/2500000000) (70139573597/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-187662257/5000000000) (-307545093/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (30337435499/10000000000) (32111043963/10000000000) hT hi17 (by norm_num)
  have hY := iadd (5992422197/2000000000) (3180349887/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (8730002307/10000000000) (5165476923/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-291649303/2500000000) (-534371533/5000000000) hM hi17 (by norm_num)
  have hYI := isub (9798745373/10000000000) (5748775529/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-14817937091/78125000) (-47322815001/250000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2150421143/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-71187648381/5000000000) (-60093520787/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (0) (8027761/80000000) hwi hi17 (by norm_num)
  have hZ := iadd (-71187648381/5000000000) (-119183571449/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (80710577/2500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-110634010227/2500000000) (-417659296447/10000000000) hw hi17 (by norm_num)
  have hZI := isub (417659296447/10000000000) (27678680201/625000000) g3 g4 (by norm_num)
  have hPR2 : (1354724753/625000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (52634078739/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1568264409/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (29901643707/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1354724753/625000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 17 σ t (1/2) (33/64) (14093/1024) (4069075/16777216) (1354724753/625000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

end RB2_H_c15
end EM

#print axioms EM.RB2_H_c15.tile0
#print axioms EM.RB2_H_c15.tile1
#print axioms EM.RB2_H_c15.tile2
#print axioms EM.RB2_H_c15.tile3
#print axioms EM.RB2_H_c15.tile4
#print axioms EM.RB2_H_c15.tile5
#print axioms EM.RB2_H_c15.tile6
#print axioms EM.RB2_H_c15.tile7
#print axioms EM.RB2_H_c15.tile8
#print axioms EM.RB2_H_c15.tile9
