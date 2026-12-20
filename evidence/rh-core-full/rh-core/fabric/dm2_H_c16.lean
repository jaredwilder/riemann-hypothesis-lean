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
namespace RB2_H_c16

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

theorem logb19 : (2944438979165499/1000000000000000) ≤ Real.log (((19:ℕ)):ℝ) ∧ Real.log (((19:ℕ)):ℝ) ≤ (368054872395917/125000000000000) :=
  log_next 18 (by norm_num) 40 (361296469736903/125000000000000) (144518587894853/50000000000000) (2944438979165499/1000000000000000) (368054872395917/125000000000000) logb18.1 logb18.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb20 : (2995732273553049/1000000000000000) ≤ Real.log (((20:ℕ)):ℝ) ∧ Real.log (((20:ℕ)):ℝ) ≤ (2995732273554887/1000000000000000) :=
  log_next 19 (by norm_num) 40 (2944438979165499/1000000000000000) (368054872395917/125000000000000) (2995732273553049/1000000000000000) (2995732273554887/1000000000000000) logb19.1 logb19.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb21 : (3044522437722481/1000000000000000) ≤ Real.log (((21:ℕ)):ℝ) ∧ Real.log (((21:ℕ)):ℝ) ≤ (19028265235777/6250000000000) :=
  log_next 20 (by norm_num) 40 (2995732273553049/1000000000000000) (2995732273554887/1000000000000000) (3044522437722481/1000000000000000) (19028265235777/6250000000000) logb20.1 logb20.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-4974477247/5000000000) ≤ Real.cos (6641/2048) ∧ Real.cos (6641/2048) ≤ (-9948954493/10000000000)) ∧ ((-201822149/2000000000) ≤ Real.sin (6641/2048) ∧ Real.sin (6641/2048) ≤ (-126138843/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4098657173/5000000000) ≤ Real.cos (5185/2048) ∧ Real.cos (5185/2048) ≤ (-1639462869/2000000000)) ∧ ((2863740453/5000000000) ≤ Real.sin (5185/2048) ∧ Real.sin (5185/2048) ≤ (5727480907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((2449093719/2500000000) ≤ Real.cos (207/1024) ∧ Real.cos (207/1024) ≤ (9796374877/10000000000)) ∧ ((250968103/1250000000) ≤ Real.sin (207/1024) ∧ Real.sin (207/1024) ≤ (80309793/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-4959445983/5000000000) ≤ Real.cos (6695/2048) ∧ Real.cos (6695/2048) ≤ (-1983778393/2000000000)) ∧ ((-1271055537/10000000000) ≤ Real.sin (6695/2048) ∧ Real.sin (6695/2048) ≤ (-79440971/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((873343699/1000000000) ≤ Real.cos (5913/1024) ∧ Real.cos (5913/1024) ≤ (8733436991/10000000000)) ∧ ((-1217761223/2500000000) ≤ Real.sin (5913/1024) ∧ Real.sin (5913/1024) ≤ (-4871044891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-195285089/5000000000) ≤ Real.cos (3297/2048) ∧ Real.cos (3297/2048) ≤ (-390570177/10000000000)) ∧ ((1998473967/2000000000) ≤ Real.sin (3297/2048) ∧ Real.sin (3297/2048) ≤ (2498092459/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-9543765097/10000000000) ≤ Real.cos (7055/2048) ∧ Real.cos (7055/2048) ≤ (-1192970637/1250000000)) ∧ ((-373257363/1250000000) ≤ Real.sin (7055/2048) ∧ Real.sin (7055/2048) ≤ (-2986058903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1719596247/5000000000) ≤ Real.cos (5185/1024) ∧ Real.cos (5185/1024) ≤ (687838499/2000000000)) ∧ ((-9389992279/10000000000) ≤ Real.sin (5185/1024) ∧ Real.sin (5185/1024) ≤ (-4694996139/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 34 64 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 33 64 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9740037263/10000000000) ≤ Real.cos (117/512) ∧ Real.cos (117/512) ≤ (608752329/625000000)) ∧ ((566329967/2500000000) ≤ Real.sin (117/512) ∧ Real.sin (117/512) ≤ (2265319869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 34 64 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 33 64 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((81761391/2500000000) ≤ Real.cos (1575/1024) ∧ Real.cos (1575/1024) ≤ (65409113/2000000000)) ∧ ((9994650629/10000000000) ≤ Real.sin (1575/1024) ∧ Real.sin (1575/1024) ≤ (999465063/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 34 64 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 33 64 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4590164223/5000000000) ≤ Real.cos (5599/2048) ∧ Real.cos (5599/2048) ≤ (-1836065689/2000000000)) ∧ ((198252173/500000000) ≤ Real.sin (5599/2048) ∧ Real.sin (5599/2048) ≤ (3965043461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 34 64 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 33 64 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-769721391/1000000000) ≤ Real.cos (1963/512) ∧ Real.cos (1963/512) ≤ (-7697213909/10000000000)) ∧ ((-1276759931/2000000000) ≤ Real.sin (1963/512) ∧ Real.sin (1963/512) ≤ (-3191899827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 34 64 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 33 64 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1396917267/10000000000) ≤ Real.cos (4969/1024) ∧ Real.cos (4969/1024) ≤ (349229317/2500000000)) ∧ ((-4950975211/5000000000) ≤ Real.sin (4969/1024) ∧ Real.sin (4969/1024) ≤ (-9901950421/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 34 64 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 33 64 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((8858822171/10000000000) ≤ Real.cos (1485/256) ∧ Real.cos (1485/256) ≤ (2214705543/2500000000)) ∧ ((-289943891/625000000) ≤ Real.sin (1485/256) ∧ Real.sin (1485/256) ≤ (-927820451/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 34 64 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 33 64 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-1987832923/2000000000) ≤ Real.cos (1665/512) ∧ Real.cos (1665/512) ≤ (-4969582307/5000000000)) ∧ ((-220273173/2000000000) ≤ Real.sin (1665/512) ∧ Real.sin (1665/512) ≤ (-137670733/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((-828033053/1000000000) ≤ Real.cos (5215/2048) ∧ Real.cos (5215/2048) ≤ (-8280330529/10000000000)) ∧ ((700849109/1250000000) ≤ Real.sin (5215/2048) ∧ Real.sin (5215/2048) ≤ (5606792873/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((1951701083/2000000000) ≤ Real.cos (451/2048) ∧ Real.cos (451/2048) ≤ (1219813177/1250000000)) ∧ ((436878567/2000000000) ≤ Real.sin (451/2048) ∧ Real.sin (451/2048) ≤ (546098209/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((-1236252563/1250000000) ≤ Real.cos (3369/1024) ∧ Real.cos (3369/1024) ≤ (-9890020503/10000000000)) ∧ ((-1479018069/10000000000) ≤ Real.sin (3369/1024) ∧ Real.sin (3369/1024) ≤ (-369754517/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((2211298263/2500000000) ≤ Real.cos (5937/1024) ∧ Real.cos (5937/1024) ≤ (8845193053/10000000000)) ∧ ((-4665035891/10000000000) ≤ Real.sin (5937/1024) ∧ Real.sin (5937/1024) ≤ (-466503589/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-644129543/10000000000) ≤ Real.cos (3349/2048) ∧ Real.cos (3349/2048) ≤ (-322064771/5000000000)) ∧ ((9979233293/10000000000) ≤ Real.sin (3349/2048) ∧ Real.sin (3349/2048) ≤ (4989616647/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-4729278801/5000000000) ≤ Real.cos (7111/2048) ∧ Real.cos (7111/2048) ≤ (-9458557601/10000000000)) ∧ ((-3245872473/10000000000) ≤ Real.sin (7111/2048) ∧ Real.sin (7111/2048) ≤ (-405734059/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((231765031/625000000) ≤ Real.cos (10429/2048) ∧ Real.cos (10429/2048) ≤ (3708240497/10000000000)) ∧ ((-9287031411/10000000000) ≤ Real.sin (10429/2048) ∧ Real.sin (10429/2048) ≤ (-928703141/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((9667005779/10000000000) ≤ Real.cos (265/1024) ∧ Real.cos (265/1024) ≤ (483350289/500000000)) ∧ ((1279550629/5000000000) ≤ Real.sin (265/1024) ∧ Real.sin (265/1024) ≤ (2559101259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((4860539/5000000000) ≤ Real.cos (3215/2048) ∧ Real.cos (3215/2048) ≤ (9721079/10000000000)) ∧ ((399999811/400000000) ≤ Real.sin (3215/2048) ∧ Real.sin (3215/2048) ≤ (2499998819/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-186102177/200000000) ≤ Real.cos (2833/1024) ∧ Real.cos (2833/1024) ≤ (-9305108849/10000000000)) ∧ ((457830299/1250000000) ≤ Real.sin (2833/1024) ∧ Real.sin (2833/1024) ≤ (3662642393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((-1869451807/2500000000) ≤ Real.cos (7921/2048) ∧ Real.cos (7921/2048) ≤ (-7477807227/10000000000)) ∧ ((-331972887/500000000) ≤ Real.sin (7921/2048) ∧ Real.sin (7921/2048) ≤ (-6639457739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((347857929/2000000000) ≤ Real.cos (10009/2048) ∧ Real.cos (10009/2048) ≤ (869644823/5000000000)) ∧ ((-1969516403/2000000000) ≤ Real.sin (10009/2048) ∧ Real.sin (10009/2048) ≤ (-4923791007/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((9018518667/10000000000) ≤ Real.cos (11953/2048) ∧ Real.cos (11953/2048) ≤ (2254629667/2500000000)) ∧ ((-4320453801/10000000000) ≤ Real.sin (11953/2048) ∧ Real.sin (11953/2048) ≤ (-21602269/50000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((9043602829/10000000000) ≤ Real.cos (903/2048) ∧ Real.cos (903/2048) ≤ (904360283/1000000000)) ∧ ((266731137/625000000) ≤ Real.sin (903/2048) ∧ Real.sin (903/2048) ≤ (4267698193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 34 64 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 33 64 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((-124113761/125000000) ≤ Real.cos (3339/1024) ∧ Real.cos (3339/1024) ≤ (-9929100879/10000000000)) ∧ ((-1188678141/10000000000) ≤ Real.sin (3339/1024) ∧ Real.sin (3339/1024) ≤ (-59433907/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 33 64 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 32 64 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((-835889081/1000000000) ≤ Real.cos (1311/512) ∧ Real.cos (1311/512) ≤ (-8358890809/10000000000)) ∧ ((1372245979/2500000000) ≤ Real.sin (1311/512) ∧ Real.sin (1311/512) ≤ (5488983917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 33 64 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 32 64 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((9716297251/10000000000) ≤ Real.cos (489/2048) ∧ Real.cos (489/2048) ≤ (2429074313/2500000000)) ∧ ((2365072457/10000000000) ≤ Real.sin (489/2048) ∧ Real.sin (489/2048) ≤ (1182536229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 33 64 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 32 64 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((-394271573/400000000) ≤ Real.cos (6781/2048) ∧ Real.cos (6781/2048) ≤ (-2464197331/2500000000)) ∧ ((-84316431/500000000) ≤ Real.sin (6781/2048) ∧ Real.sin (6781/2048) ≤ (-1686328619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 33 64 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 32 64 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((2238566367/2500000000) ≤ Real.cos (11923/2048) ∧ Real.cos (11923/2048) ≤ (8954265469/10000000000)) ∧ ((-4452092757/10000000000) ≤ Real.sin (11923/2048) ∧ Real.sin (11923/2048) ≤ (-1113023189/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 33 64 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 32 64 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((-22553417/250000000) ≤ Real.cos (1701/1024) ∧ Real.cos (1701/1024) ≤ (-902136679/10000000000)) ∧ ((9959224337/10000000000) ≤ Real.sin (1701/1024) ∧ Real.sin (1701/1024) ≤ (4979612169/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 33 64 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 32 64 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((-4683139283/5000000000) ≤ Real.cos (7167/2048) ∧ Real.cos (7167/2048) ≤ (-1873255713/2000000000)) ∧ ((-3503259317/10000000000) ≤ Real.sin (7167/2048) ∧ Real.sin (7167/2048) ≤ (-875814829/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 33 64 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 32 64 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((994672821/2500000000) ≤ Real.cos (10489/2048) ∧ Real.cos (10489/2048) ≤ (795738257/2000000000)) ∧ ((-9174421817/10000000000) ≤ Real.sin (10489/2048) ∧ Real.sin (10489/2048) ≤ (-1146802727/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 33 64 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 32 64 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((1917023069/2000000000) ≤ Real.cos (37/128) ∧ Real.cos (37/128) ≤ (4792557673/5000000000)) ∧ ((2850537459/10000000000) ≤ Real.sin (37/128) ∧ Real.sin (37/128) ≤ (142526873/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 33 64 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 32 64 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt86 : ((-153806599/5000000000) ≤ Real.cos (205/128) ∧ Real.cos (205/128) ≤ (-307613197/10000000000)) ∧ ((4997633793/5000000000) ≤ Real.sin (205/128) ∧ Real.sin (205/128) ≤ (9995267587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp87 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 33 64 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 32 64 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt89 : ((-588745703/625000000) ≤ Real.cos (5733/2048) ∧ Real.cos (5733/2048) ≤ (-9419931247/10000000000)) ∧ ((3356321691/10000000000) ≤ Real.sin (5733/2048) ∧ Real.sin (5733/2048) ≤ (839080423/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp90 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 33 64 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 32 64 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt92 : ((-906239151/1250000000) ≤ Real.cos (3995/1024) ∧ Real.cos (3995/1024) ≤ (-7249913207/10000000000)) ∧ ((-6887580017/10000000000) ≤ Real.sin (3995/1024) ∧ Real.sin (3995/1024) ≤ (-430473751/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp93 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 33 64 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 32 64 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt95 : ((519892959/2500000000) ≤ Real.cos (315/64) ∧ Real.cos (315/64) ≤ (2079571837/10000000000)) ∧ ((-9781379299/10000000000) ≤ Real.sin (315/64) ∧ Real.sin (315/64) ≤ (-4890689649/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp96 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 33 64 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 32 64 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt98 : ((1833351611/2000000000) ≤ Real.cos (6013/1024) ∧ Real.cos (6013/1024) ≤ (1145844757/1250000000)) ∧ ((-3996316649/10000000000) ≤ Real.sin (6013/1024) ∧ Real.sin (6013/1024) ≤ (-499539581/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 33 64 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 32 64 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((4440643227/5000000000) ≤ Real.cos (489/1024) ∧ Real.cos (489/1024) ≤ (1776257291/2000000000)) ∧ ((4595949403/10000000000) ≤ Real.sin (489/1024) ∧ Real.sin (489/1024) ≤ (1148987351/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 33 64 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 32 64 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((639764549/2500000000) ≤ Real.cos (2687/2048) ∧ Real.cos (2687/2048) ≤ (2559058197/10000000000)) ∧ ((9667017179/10000000000) ≤ Real.sin (2687/2048) ∧ Real.sin (2687/2048) ≤ (483350859/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 33 64 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 32 64 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((-630109037/1250000000) ≤ Real.cos (4299/2048) ∧ Real.cos (4299/2048) ≤ (-1008174459/2000000000)) ∧ ((1727305491/2000000000) ≤ Real.sin (4299/2048) ∧ Real.sin (4299/2048) ≤ (269891483/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 33 64 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 32 64 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((-9917645971/10000000000) ≤ Real.cos (6697/2048) ∧ Real.cos (6697/2048) ≤ (-991764597/1000000000)) ∧ ((-1280741347/10000000000) ≤ Real.sin (6697/2048) ∧ Real.sin (6697/2048) ≤ (-640370673/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-527399761/625000000) ≤ Real.cos (2637/1024) ∧ Real.cos (2637/1024) ≤ (-337535847/400000000)) ∧ ((670744339/1250000000) ≤ Real.sin (2637/1024) ∧ Real.sin (2637/1024) ≤ (5365954713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((9671985583/10000000000) ≤ Real.cos (263/1024) ∧ Real.cos (263/1024) ≤ (604499099/625000000)) ∧ ((1270107759/5000000000) ≤ Real.sin (263/1024) ∧ Real.sin (263/1024) ≤ (2540215519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-9818287643/10000000000) ≤ Real.cos (6825/2048) ∧ Real.cos (6825/2048) ≤ (-4909143821/5000000000)) ∧ ((-474422529/2500000000) ≤ Real.sin (6825/2048) ∧ Real.sin (6825/2048) ≤ (-379538023/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((905614259/1000000000) ≤ Real.cos (11971/2048) ∧ Real.cos (11971/2048) ≤ (9056142591/10000000000)) ∧ ((-2120511813/5000000000) ≤ Real.sin (11971/2048) ∧ Real.sin (11971/2048) ≤ (-33928189/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((-57734483/500000000) ≤ Real.cos (1727/1024) ∧ Real.cos (1727/1024) ≤ (-1154689659/10000000000)) ∧ ((9933110881/10000000000) ≤ Real.sin (1727/1024) ∧ Real.sin (1727/1024) ≤ (4966555441/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-4632580451/5000000000) ≤ Real.cos (903/256) ∧ Real.cos (903/256) ≤ (-9265160901/10000000000)) ∧ ((-1881275729/5000000000) ≤ Real.sin (903/256) ∧ Real.sin (903/256) ≤ (-3762551457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((1060326501/2500000000) ≤ Real.cos (2637/512) ∧ Real.cos (2637/512) ≤ (848261201/2000000000)) ∧ ((-4528005173/5000000000) ≤ Real.sin (2637/512) ∧ Real.sin (2637/512) ≤ (-1811202069/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((4747220503/5000000000) ≤ Real.cos (327/1024) ∧ Real.cos (327/1024) ≤ (9494441007/10000000000)) ∧ ((784840349/2500000000) ≤ Real.sin (327/1024) ∧ Real.sin (327/1024) ≤ (3139361397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((-123952857/2000000000) ≤ Real.cos (209/128) ∧ Real.cos (209/128) ≤ (-154941071/2500000000)) ∧ ((9980776133/10000000000) ≤ Real.sin (209/128) ∧ Real.sin (209/128) ≤ (4990388067/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-238116819/250000000) ≤ Real.cos (725/256) ∧ Real.cos (725/256) ≤ (-9524672759/10000000000)) ∧ ((304640917/1000000000) ≤ Real.sin (725/256) ∧ Real.sin (725/256) ≤ (3046409171/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt121 : ((-7010309263/10000000000) ≤ Real.cos (2015/512) ∧ Real.cos (2015/512) ≤ (-3505154631/5000000000)) ∧ ((-7131308719/10000000000) ≤ Real.sin (2015/512) ∧ Real.sin (2015/512) ≤ (-3565654359/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt122 : ((302761577/1250000000) ≤ Real.cos (1269/256) ∧ Real.cos (1269/256) ≤ (2422092617/10000000000)) ∧ ((-9702240327/10000000000) ≤ Real.sin (1269/256) ∧ Real.sin (1269/256) ≤ (-4851120163/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((9303352011/10000000000) ≤ Real.cos (12099/2048) ∧ Real.cos (12099/2048) ≤ (2325838003/2500000000)) ∧ ((-458387823/1250000000) ≤ Real.sin (12099/2048) ∧ Real.sin (12099/2048) ≤ (-3667102583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((2176765169/2500000000) ≤ Real.cos (1053/2048) ∧ Real.cos (1053/2048) ≤ (8707060677/10000000000)) ∧ ((983607531/2000000000) ≤ Real.sin (1053/2048) ∧ Real.sin (1053/2048) ≤ (614754707/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((2193878123/10000000000) ≤ Real.cos (691/512) ∧ Real.cos (691/512) ≤ (548469531/2500000000)) ∧ ((4878188669/5000000000) ≤ Real.sin (691/512) ∧ Real.sin (691/512) ≤ (9756377339/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((-2683033739/5000000000) ≤ Real.cos (4377/2048) ∧ Real.cos (4377/2048) ≤ (-5366067477/10000000000)) ∧ ((8438324467/10000000000) ≤ Real.sin (4377/2048) ∧ Real.sin (4377/2048) ≤ (2109581117/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((-9665777907/10000000000) ≤ Real.cos (5903/2048) ∧ Real.cos (5903/2048) ≤ (-4832888953/5000000000)) ∧ ((2563735059/10000000000) ≤ Real.sin (5903/2048) ∧ Real.sin (5903/2048) ≤ (128186753/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp128 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 33 64 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 32 64 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt130 : ((-1802835893/2000000000) ≤ Real.cos (7351/2048) ∧ Real.cos (7351/2048) ≤ (-1126772433/1250000000)) ∧ ((-4329499807/10000000000) ≤ Real.sin (7351/2048) ∧ Real.sin (7351/2048) ≤ (-2164749903/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 33 64 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 32 64 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((-2177844717/5000000000) ≤ Real.cos (1091/256) ∧ Real.cos (1091/256) ≤ (-4355689433/10000000000)) ∧ ((-9001553731/10000000000) ≤ Real.sin (1091/256) ∧ Real.sin (1091/256) ≤ (-900155373/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 33 64 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 32 64 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 34 64 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 33 64 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 34 64 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 33 64 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (17/32) 34 64 (3510603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 33 64 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 35 64 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 34 64 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 35 64 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 34 64 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 35 64 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 34 64 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 35 64 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 34 64 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 35 64 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 34 64 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 35 64 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 34 64 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 35 64 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 34 64 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 35 64 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 34 64 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 35 64 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 34 64 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 35 64 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 34 64 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 36 64 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 35 64 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 36 64 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 35 64 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 36 64 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 35 64 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 36 64 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 35 64 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 36 64 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 35 64 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 36 64 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 35 64 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 36 64 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 35 64 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (28159/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (28159/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9759165728706262303/1024000000000000000) := imul_nn (2437452060435772731/256000000000000000) (9759165728706262303/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1697697/524288) (1702495/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6641/2048) (2399/524288) (by norm_num) hx2
  have hc2r : (-1244196489/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4972116461/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244196489/1250000000) (-4972116461/5000000000) (imul_py (-4974477247/5000000000) (-497442517/500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2308709/5000000000) (2308709/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1054634469/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-192715291/2000000000) := sin_encl2 _ (6641/2048) (iadd (-1054634469/10000000000) (-192715291/2000000000) (imul_py (-201822149/2000000000) (-1009100179/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11380931/2500000000) (11380931/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1244196489/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4972116461/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1054634469/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-192715291/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1740606031/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3440479809/5000000000) := imul_px (-1740606031/2500000000) (-3440479809/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-737706277/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-133350269/2000000000) := imul_px (-737706277/10000000000) (-133350269/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (759393969/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1559520191/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-737706277/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-133350269/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30935823436630342841/2048000000000000000) := imul_nn (3863270113098131437/256000000000000000) (30935823436630342841/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323545/524288) (1331175/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5185/2048) (3815/524288) (by norm_num) hx3
  have hc3r : (-4119495281/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8155421113/10000000000) := cos_encl2 _ (5185/2048) (isub (-4119495281/5000000000) (-8155421113/10000000000) (imul_py (-4098657173/5000000000) (-8197097329/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-5209527/1250000000) (5209527/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (566768123/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5787128953/10000000000) := sin_encl2 _ (5185/2048) (iadd (566768123/1000000000) (5787128953/10000000000) (imul_nn (1431832319/2500000000) (5727480907/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-29824023/5000000000) (29824023/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4119495281/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8155421113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (566768123/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5787128953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4675827467/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4549625163/10000000000) := imul_px (-4675827467/10000000000) (-4549625163/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1580900899/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3284336389/10000000000) := imul_nn (1580900899/5000000000) (3284336389/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1638251591/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1430584781/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2424095521/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (654396261/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1951833145740002201/102400000000000000) := imul_nn (4874904120874815807/256000000000000000) (1951833145740002201/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (12647/65536) (13849/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (207/1024) (601/65536) (by norm_num) hx4
  have hc4r : (1955510171/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907393483/5000000000) := cos_encl2 _ (207/1024) (isub (1955510171/2000000000) (4907393483/5000000000) (imul_nn (153061921/156250000) (9796374877/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18412089/10000000000) (18412089/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917822427/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2097582797/10000000000) := sin_encl2 _ (207/1024) (iadd (1917822427/10000000000) (2097582797/10000000000) (imul_nn (2007660399/10000000000) (80309793/400000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-22459493/2500000000) (22459493/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1955510171/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4907393483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917822427/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2097582797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2340752953/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (960447933/2000000000) := imul_nn (2340752953/5000000000) (960447933/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (918256233/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (256579571/2500000000) := imul_nn (918256233/10000000000) (256579571/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (608650863/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (842913721/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1671175877/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (113871979/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4532016217625688341/204800000000000000) := imul_nn (11319176838142463511/512000000000000000) (4532016217625688341/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (106765/32768) (107475/32768) hx5r (by norm_num)
  have hd5 := dtrig _ (6695/2048) (355/32768) (by norm_num) hx5
  have hc5r : (-2483165563/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9904539589/10000000000) := cos_encl2 _ (6695/2048) (isub (-2483165563/2500000000) (-9904539589/10000000000) (imul_py (-4959445983/5000000000) (-79346479/80000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-6885143/5000000000) (6885143/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-344628559/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-232704449/2000000000) := sin_encl2 _ (6695/2048) (iadd (-344628559/2500000000) (-232704449/2000000000) (imul_py (-1271055537/10000000000) (-79436309/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-107458699/10000000000) (107458699/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2483165563/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9904539589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-344628559/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-232704449/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4331710441/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4212174011/10000000000) := imul_px (-4331710441/10000000000) (-4212174011/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-601180667/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-247409691/5000000000) := imul_px (-601180667/10000000000) (-247409691/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-644228063/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-840519127/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2741171087/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1574541973/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10090830978803572451/409600000000000000) := imul_nn (12601444347074341993/512000000000000000) (10090830978803572451/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1510621/262144) (1516835/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5913/1024) (3107/262144) (by norm_num) hx6
  have hc6r : (4337545329/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8791169903/10000000000) := cos_encl2 _ (5913/1024) (isub (4337545329/5000000000) (8791169903/10000000000) (imul_nn (873282357/1000000000) (8733436991/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3608307/625000000) (3608307/625000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4974555897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4767191753/10000000000) := sin_encl2 _ (5913/1024) (iadd (-4974555897/10000000000) (-4767191753/10000000000) (imul_py (-1217761223/2500000000) (-2435351379/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-20702201/2000000000) (20702201/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4337545329/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8791169903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4974555897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4767191753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3348736819/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (872474259/2500000000) := imul_nn (3348736819/10000000000) (872474259/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-987393491/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-230027431/1250000000) := imul_px (-987393491/5000000000) (-230027431/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2060280693/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2649377909/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (153276821/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (654432249/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13698720971818412109/512000000000000000) := imul_nn (13685586078299447507/512000000000000000) (13698720971818412109/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (209311/131072) (212705/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3297/2048) (1697/131072) (by norm_num) hx7
  have hc7r : (-103988443/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65291351/2500000000) := cos_encl2 _ (3297/2048) (isub (-103988443/2000000000) (-65291351/2500000000) (imul_py (-195285089/5000000000) (-390537441/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-129372037/10000000000) (129372037/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4993237797/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9997426581/10000000000) := sin_encl2 _ (3297/2048) (iadd (4993237797/5000000000) (9997426581/10000000000) (imul_nn (9991532339/10000000000) (2498092459/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1011349/2000000000) (1011349/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-103988443/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-65291351/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4993237797/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9997426581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-11914659/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-92887463/10000000000) := imul_px (-11914659/625000000) (-92887463/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3551842503/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3665512809/10000000000) := imul_nn (3551842503/10000000000) (3665512809/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1869646149/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1278245223/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (269889163/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4974377307/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58554994372187591593/2048000000000000000) := imul_nn (14624712362627710733/512000000000000000) (58554994372187591593/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1798873/524288) (1813287/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7055/2048) (7207/524288) (by norm_num) hx8
  have hc8r : (-2396203061/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1900363251/2000000000) := cos_encl2 _ (7055/2048) (isub (-2396203061/2500000000) (-1900363251/2000000000) (imul_py (-9543765097/10000000000) (-4771431701/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-41047147/10000000000) (41047147/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-779312499/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356823211/1250000000) := sin_encl2 _ (7055/2048) (iadd (-779312499/2500000000) (-356823211/1250000000) (imul_py (-373257363/1250000000) (-149288839/500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-32797773/2500000000) (32797773/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2396203061/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1900363251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-779312499/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-356823211/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3280409317/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-787009359/2500000000) := imul_px (-3280409317/10000000000) (-787009359/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-533440597/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-236437497/2500000000) := imul_px (-533440597/5000000000) (-236437497/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-44086349/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-59154699/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1625672707/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4028627319/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61871646873235708649/2048000000000000000) := imul_nn (3863270113099763093/128000000000000000) (61871646873235708649/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1323545/262144) (1331175/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5185/1024) (3815/262144) (by norm_num) hx9
  have hc9r : (3302175081/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3575845711/10000000000) := cos_encl2 _ (5185/1024) (isub (3302175081/10000000000) (3575845711/10000000000) (imul_nn (3438828297/10000000000) (687838499/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-4270413/312500000) (4270413/312500000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9440043089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4669473553/5000000000) := sin_encl2 _ (5185/1024) (iadd (-9440043089/10000000000) (-4669473553/5000000000) (imul_py (-9389992279/10000000000) (-2347249479/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-5005081/1000000000) (5005081/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3302175081/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3575845711/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9440043089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4669473553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (513840721/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (575861043/5000000000) := imul_nn (513840721/5000000000) (575861043/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1520242621/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2906406353/10000000000) := imul_px (-1520242621/5000000000) (-2906406353/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-191540863/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (70021887/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (52715043/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (561110483/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32419246816822229571/1024000000000000000) := imul_nn (1619408095902054263/51200000000000000) (32419246816822229571/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (255745/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (117/512) (16129/1048576) (by norm_num) hx10
  have hc10r : (303251259/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9774881991/10000000000) := cos_encl2 _ (117/512) (isub (303251259/312500000) (9774881991/10000000000) (imul_nn (1947777003/2000000000) (608752329/625000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-34844727/10000000000) (34844727/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2115232447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1207569651/5000000000) := sin_encl2 _ (117/512) (iadd (2115232447/10000000000) (1207569651/5000000000) (imul_nn (56626297/250000000) (2265319869/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-149819433/10000000000) (149819433/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (303251259/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9774881991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2115232447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1207569651/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2855632603/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (745464113/2500000000) := imul_nn (2855632603/10000000000) (745464113/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (622454829/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (92093167/1250000000) := imul_nn (622454829/10000000000) (92093167/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2472550877/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (885507887/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (833315001/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (929483151/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (8432198726792176661/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67522332986754446817/2048000000000000000) := imul_nn (8432198726792176661/256000000000000000) (67522332986754446817/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1596145/1048576) (1629455/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1575/1024) (16655/1048576) (by norm_num) hx11
  have hc11r : (84127409/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30362191/625000000) := cos_encl2 _ (1575/1024) (isub (84127409/5000000000) (30362191/625000000) (imul_nn (327004309/10000000000) (65409113/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-158749491/10000000000) (158749491/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9988195273/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999845241/10000000000) := sin_encl2 _ (1575/1024) (iadd (9988195273/10000000000) (9999845241/10000000000) (imul_nn (2498347471/2500000000) (999465063/1000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-5194611/10000000000) (5194611/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (84127409/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (30362191/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9988195273/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9999845241/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (2353409/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (141086423/10000000000) := imul_nn (2353409/500000000) (141086423/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (558826407/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (726048141/2500000000) := imul_nn (558826407/2000000000) (726048141/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2519619057/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3683117971/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (906861759/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2381579433/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (17476348467952414079/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (69972486351405437987/2048000000000000000) := imul_nn (17476348467952414079/512000000000000000) (69972486351405437987/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1424721/524288) (1441967/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5599/2048) (8623/524288) (by norm_num) hx12
  have hc12r : (-9245541783/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56961709/62500000) := cos_encl2 _ (5599/2048) (isub (-9245541783/10000000000) (-56961709/62500000) (imul_py (-4590164223/5000000000) (-9179086777/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-65213337/10000000000) (65213337/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (762703539/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4116032941/10000000000) := sin_encl2 _ (5599/2048) (iadd (762703539/2000000000) (4116032941/10000000000) (imul_nn (158580287/400000000) (3965043461/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-3774737/250000000) (3774737/250000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9245541783/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-56961709/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (762703539/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4116032941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-641829597/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2434376223/10000000000) := imul_px (-641829597/2500000000) (-2434376223/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (127326993/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (142868413/1250000000) := imul_nn (127326993/1250000000) (142868413/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-47699331/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (312185437/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (232303149/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (590610617/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (18039288831020392767/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7222640895678456637/204800000000000000) := imul_nn (18039288831020392767/512000000000000000) (7222640895678456637/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4002473/1048576) (4037975/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1963/512) (17751/1048576) (by norm_num) hx13
  have hc13r : (-3902641583/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7588041719/10000000000) := cos_encl2 _ (1963/512) (isub (-3902641583/5000000000) (-7588041719/10000000000) (imul_py (-769721391/1000000000) (-307844439/400000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-13508657/1250000000) (13508657/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6514103271/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6252581303/10000000000) := sin_encl2 _ (1963/512) (iadd (-6514103271/10000000000) (-6252581303/10000000000) (imul_py (-1276759931/2000000000) (-6382884919/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-1017997/78125000) (1017997/78125000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3902641583/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7588041719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6514103271/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6252581303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-519938357/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1942437687/10000000000) := imul_px (-519938357/2500000000) (-1942437687/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-347142527/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-800288797/5000000000) := imul_px (-347142527/2000000000) (-800288797/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2127452759/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-693695939/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (582070069/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (16818471/39062500) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (232006127489718907/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9289151918082653021/256000000000000000) := imul_nn (232006127489718907/6400000000000000) (9289151918082653021/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5069893/1048576) (5106619/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (4969/1024) (18363/1048576) (by norm_num) hx14
  have hc14r : (1223296923/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1570323407/10000000000) := cos_encl2 _ (4969/1024) (isub (1223296923/10000000000) (1570323407/10000000000) (imul_nn (698351531/5000000000) (349229317/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-173406139/10000000000) (173406139/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9926413687/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9875968783/10000000000) := sin_encl2 _ (4969/1024) (iadd (-9926413687/10000000000) (-9875968783/10000000000) (imul_py (-4950975211/5000000000) (-618777003/625000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-4892653/2000000000) (4892653/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1223296923/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1570323407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9926413687/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9875968783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (37632329/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (402732927/10000000000) := imul_nn (37632329/1250000000) (402732927/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-318222159/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-151907399/625000000) := imul_px (-318222159/1250000000) (-151907399/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-1826394127/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-72740753/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (364573073/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (117188137/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (19045717064345238943/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (297874943800243381/8000000000000000) := imul_nn (19045717064345238943/512000000000000000) (297874943800243381/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3031819/524288) (3050741/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (1485/256) (9461/524288) (by norm_num) hx15
  have hc15r : (1754733043/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4471268373/5000000000) := cos_encl2 _ (1485/256) (isub (1754733043/2000000000) (4471268373/5000000000) (imul_nn (8857379789/10000000000) (2214705543/2500000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-41857287/5000000000) (41857287/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-4798963471/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4478485707/10000000000) := sin_encl2 _ (1485/256) (iadd (-4798963471/10000000000) (-4478485707/10000000000) (imul_py (-289943891/625000000) (-2319173461/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-31972243/2000000000) (31972243/2000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (1754733043/2000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4471268373/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-4798963471/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4478485707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (52038207/250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (553323331/2500000000) := imul_nn (52038207/250000000) (553323331/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-593875883/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1062508589/10000000000) := imul_px (-593875883/5000000000) (-1062508589/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (255134153/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (240291289/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-823178693/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (812501603/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-186225749/2000000000) (-59797067/5000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-11318305087/10000000000) (1396437539/1250000000) hT hI15 (by norm_num)
  have e3 := icmul (156114621/50000000) (1659969993/500000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (296460787/156250000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (22125653019/5000000000) := iadd (296460787/156250000) (22125653019/5000000000) (iadd (-1531179229/1250000000) (5525953089/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3504606441/10000000000) (26431103153/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-49194433/1250000000) (19936359/500000000) hM hI15 (by norm_num)
  have f3 := icmul (-1781627649/1000000000) (-3187525767/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (148777407/78125000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (44640935107/10000000000) := isub (148777407/78125000) (44640935107/10000000000) (isub (3105879261/10000000000) (26824658617/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-536031977/5000000000) (-975716381/10000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-8165503413/5000000000) (-7297483307/5000000000) hT hi15 (by norm_num)
  have hY := iadd (-870153539/500000000) (-3114136599/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5718511091/2000000000) (950990703/312500000) hT hr15 (by norm_num)
  have v2 := imul_nx (498050901/10000000000) (287658631/5000000000) hM hi15 (by norm_num)
  have hYI := isub (28017238193/10000000000) (5986730319/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1893063967229/10000000000) (-1889284095763/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4292602539/10000000000) (343737793/400000000) hT h2s (by norm_num)
  have g1 := imul_py (-209495292029/5000000000) (-98314956857/2500000000) hw hr15 (by norm_num)
  have g2 := imul_px (-1020687927/10000000000) (-228046353/5000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-84002254397/2000000000) (-196857960067/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (893517357/10000000000) (1901981407/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (5018451447/250000000) (224849007023/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-111977744833/5000000000) (-198836076473/10000000000) g3 g4 (by norm_num)
  have hPR2 : (24425435909/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (50765530761/10000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2832485133/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (14763835571/5000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (24425435909/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2832485133/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (33/64) (17/32) (28159/2048) (2076195/8388608) (24425435909/10000000000) (2832485133/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (28159/2048) ≤ t) (h4 : t ≤ (14093/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28159/2048) ≤ t ∧ t ≤ (14093/1024) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9759165728680637613/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4884261607821916781/512000000000000000) := imul_nn (9759165728680637613/1024000000000000000) (4884261607821916781/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3404987/1048576) (3414853/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1665/512) (4933/1048576) (by norm_num) hx2
  have hc2r : (-2486086491/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9933873277/10000000000) := cos_encl2 _ (1665/512) (isub (-2486086491/2500000000) (-9933873277/10000000000) (imul_py (-1987832923/2000000000) (-4969527313/5000000000) pt42.1 hd2.1 (by norm_num)) (imul_nx (-5181349/10000000000) (5181349/10000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1148124421/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13182439/125000000) := sin_encl2 _ (1665/512) (iadd (-1148124421/10000000000) (-13182439/125000000) (imul_py (-220273173/2000000000) (-275338419/2500000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-11689639/2500000000) (11689639/2500000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2486086491/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9933873277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1148124421/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-13182439/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3477985333/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1718447803/2500000000) := imul_px (-3477985333/5000000000) (-1718447803/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-200775391/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-364866073/5000000000) := imul_px (-200775391/2500000000) (-364866073/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1522014667/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (781552197/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-200775391/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-364866073/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15467911718289532651/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15482742984212202907/1024000000000000000) := imul_nn (15467911718289532651/1024000000000000000) (15482742984212202907/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2662345/1048576) (2677815/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5215/2048) (7735/1048576) (by norm_num) hx3
  have hc3r : (-2080422499/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4119372887/5000000000) := cos_encl2 _ (5215/2048) (isub (-2080422499/2500000000) (-4119372887/5000000000) (imul_py (-828033053/1000000000) (-207002631/250000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-20679733/5000000000) (20679733/5000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5545559051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2833937073/5000000000) := sin_encl2 _ (5215/2048) (iadd (5545559051/10000000000) (2833937073/5000000000) (imul_nn (1401660081/2500000000) (5606792873/10000000000) pt43.2 hd3.1 (by norm_num)) (imul_nx (-61081273/10000000000) (61081273/10000000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2080422499/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4119372887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5545559051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2833937073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2361380703/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4596109087/10000000000) := imul_px (-2361380703/5000000000) (-4596109087/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (773418523/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3216656387/10000000000) := imul_nn (773418523/2500000000) (3216656387/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-209841509/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1469900299/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (143160783/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2486924241/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19518331457374369161/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (976852321563757627/51200000000000000) := imul_nn (19518331457374369161/1024000000000000000) (976852321563757627/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (55269/262144) (60187/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (451/2048) (2459/262144) (by norm_num) hx4
  have hc4r : (1217198217/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1955799153/2000000000) := cos_encl2 _ (451/2048) (isub (1217198217/1250000000) (1955799153/2000000000) (imul_nn (1951615217/2000000000) (1219813177/1250000000) pt44.1 hd4.1 (by norm_num)) (imul_px (-20490349/10000000000) (20490349/10000000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1046379313/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2275930941/10000000000) := sin_encl2 _ (451/2048) (iadd (1046379313/5000000000) (2275930941/10000000000) (imul_nn (2184296731/10000000000) (546098209/2500000000) pt44.2 hd4.1 (by norm_num)) (imul_px (-18307621/2000000000) (18307621/2000000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1217198217/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1955799153/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1046379313/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2275930941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1165592637/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (191389101/400000000) := imul_nn (1165592637/2500000000) (191389101/400000000) hp4 hc4 (by norm_num)
  have hi4 : (200403189/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (556790783/5000000000) := imul_nn (200403189/2000000000) (556790783/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (745909619/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1657413613/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3292588473/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3600505807/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45320162176205549553/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2268180849994631407/102400000000000000) := imul_nn (45320162176205549553/2048000000000000000) (2268180849994631407/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3438727/1048576) (3460985/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3369/1024) (11129/1048576) (by norm_num) hx5
  have hc5r : (-1238214747/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9873765999/10000000000) := cos_encl2 _ (3369/1024) (isub (-1238214747/1250000000) (-9873765999/10000000000) (imul_py (-1236252563/1250000000) (-9889463471/10000000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-245273/156250000) (245273/156250000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1583985223/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1373967611/10000000000) := sin_encl2 _ (3369/1024) (iadd (-1583985223/10000000000) (-1373967611/10000000000) (imul_py (-1479018069/10000000000) (-295786953/2000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-52483577/5000000000) (52483577/5000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1238214747/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9873765999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1583985223/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1373967611/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-863991967/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4199086707/10000000000) := imul_px (-863991967/2000000000) (-4199086707/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-138157629/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-29215849/500000000) := imul_px (-138157629/2000000000) (-29215849/500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1336321359/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-884259481/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (325225041/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3016188827/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50454154893966500239/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5050253239968704377/204800000000000000) := imul_nn (50454154893966500239/2048000000000000000) (5050253239968704377/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6066867/1048576) (6092109/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5937/1024) (12621/1048576) (by norm_num) hx6
  have hc6r : (4394201227/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1780268587/2000000000) := cos_encl2 _ (5937/1024) (isub (4394201227/5000000000) (1780268587/2000000000) (imul_nn (552784521/625000000) (8845193053/10000000000) pt46.1 hd6.1 (by norm_num)) (imul_nx (-28074941/5000000000) (28074941/5000000000) pt46.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4771499497/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1139558591/2500000000) := sin_encl2 _ (5937/1024) (iadd (-4771499497/10000000000) (-1139558591/2500000000) (imul_py (-4665035891/10000000000) (-466469797/1000000000) pt46.2 hd6.1 (by norm_num)) (imul_px (-53231803/5000000000) (53231803/5000000000) pt46.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4394201227/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1780268587/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4771499497/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1139558591/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (848119289/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (441704157/1250000000) := imul_nn (848119289/2500000000) (441704157/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-1894178151/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1759558239/10000000000) := imul_px (-1894178151/10000000000) (-1759558239/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2056155797/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (105974951/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (707622177/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (314157647/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (54794883887222258261/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6855927932662270743/256000000000000000) := imul_nn (54794883887222258261/2048000000000000000) (6855927932662270743/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (850539/524288) (864149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3349/2048) (6805/524288) (by norm_num) hx7
  have hc7r : (-193413769/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514549751/10000000000) := cos_encl2 _ (3349/2048) (isub (-193413769/2500000000) (-514549751/10000000000) (imul_py (-644129543/10000000000) (-161018821/2500000000) pt47.1 hd7.1 (by norm_num)) (imul_px (-129525533/10000000000) (129525533/10000000000) pt47.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9970032219/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987593779/10000000000) := sin_encl2 _ (3349/2048) (iadd (9970032219/10000000000) (9987593779/10000000000) (imul_nn (77956193/78125000) (4989616647/5000000000) pt47.2 hd7.1 (by norm_num)) (imul_nx (-1672097/2000000000) (1672097/2000000000) pt47.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-193413769/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514549751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9970032219/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9987593779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-35457157/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-91503737/5000000000) := imul_px (-35457157/1250000000) (-91503737/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1772997083/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (732381531/2000000000) := imul_nn (1772997083/5000000000) (732381531/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1772498541/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2466366301/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4253616343/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4918538243/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58554994372136173259/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29305569646906485611/1024000000000000000) := imul_nn (58554994372136173259/2048000000000000000) (29305569646906485611/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (453293/131072) (456915/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7111/2048) (1811/131072) (by norm_num) hx8
  have hc8r : (-4751702641/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4706403539/5000000000) := cos_encl2 _ (7111/2048) (isub (-4751702641/5000000000) (-4706403539/5000000000) (imul_py (-4729278801/5000000000) (-4728827379/5000000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-140149/31250000) (140149/31250000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3376559789/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3114875329/10000000000) := sin_encl2 _ (7111/2048) (iadd (-3376559789/10000000000) (-3114875329/10000000000) (imul_py (-3245872473/10000000000) (-649112529/2000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-32671829/2500000000) (32671829/2500000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4751702641/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4706403539/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3376559789/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3114875329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1626273861/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3118547893/10000000000) := imul_px (-1626273861/5000000000) (-3118547893/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1155630169/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-515993147/5000000000) := imul_px (-1155630169/10000000000) (-515993147/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1480049181/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-81522699/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1548993087/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3886551949/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15467911718296065539/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30965485968411905323/1024000000000000000) := imul_nn (15467911718296065539/512000000000000000) (30965485968411905323/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2662111/524288) (2677537/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10429/2048) (7713/524288) (by norm_num) hx9
  have hc9r : (3571214169/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1922432773/5000000000) := cos_encl2 _ (10429/2048) (isub (3571214169/10000000000) (1922432773/5000000000) (imul_nn (1853919609/5000000000) (3708240497/10000000000) pt49.1 hd9.1 (by norm_num)) (imul_nx (-136625049/10000000000) (136625049/10000000000) pt49.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9341584747/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4615736551/5000000000) := sin_encl2 _ (10429/2048) (iadd (-9341584747/10000000000) (-4615736551/5000000000) (imul_py (-9287031411/10000000000) (-4643013219/5000000000) pt49.2 hd9.1 (by norm_num)) (imul_px (-6819167/1250000000) (6819167/1250000000) pt49.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3571214169/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1922432773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9341584747/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4615736551/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1111410037/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (49534761/400000000) := imul_nn (1111410037/10000000000) (49534761/400000000) hp9 hc9 (by norm_num)
  have hi9 : (-1504386701/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-179559937/625000000) := imul_px (-1504386701/5000000000) (-179559937/625000000) hp9 hs9 (by norm_num)
  have hS9 : (-46079893/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (586187433/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (22303193/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1013592957/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6483849363359298449/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16225165857788830617/512000000000000000) := imul_nn (6483849363359298449/204800000000000000) (16225165857788830617/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (127659/524288) (143701/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (265/1024) (8021/524288) (by norm_num) hx10
  have hc10r : (1925344637/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (970615707/1000000000) := cos_encl2 _ (265/1024) (isub (1925344637/2000000000) (970615707/1000000000) (imul_nn (386634979/400000000) (483350289/500000000) pt50.1 hd10.1 (by norm_num)) (imul_px (-3915129/1000000000) (3915129/1000000000) pt50.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (482181553/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2706995267/10000000000) := sin_encl2 _ (265/1024) (iadd (482181553/2000000000) (2706995267/10000000000) (imul_nn (2558801773/10000000000) (2559101259/10000000000) pt50.2 hd10.1 (by norm_num)) (imul_px (-18486751/1250000000) (18486751/1250000000) pt50.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1925344637/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (970615707/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (482181553/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2706995267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1416440151/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2960891713/10000000000) := imul_nn (1416440151/5000000000) (2960891713/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (177365989/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (165155371/2000000000) := imul_nn (177365989/2500000000) (165155371/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1232120579/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1773539573/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (99834591/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (459842453/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33761166493351472003/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33793538079560013459/1024000000000000000) := imul_nn (33761166493351472003/1024000000000000000) (33793538079560013459/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (407361/262144) (415679/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (3215/2048) (4159/262144) (by norm_num) hx11
  have hc11r : (-148933331/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (21046783/1250000000) := cos_encl2 _ (3215/2048) (isub (-148933331/10000000000) (21046783/1250000000) (imul_nn (4859927/5000000000) (9721079/10000000000) pt51.1 hd11.1 (by norm_num)) (imul_px (-31730637/2000000000) (31730637/2000000000) pt51.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9998582503/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000029901/2000000000) := sin_encl2 _ (3215/2048) (iadd (9998582503/10000000000) (2000029901/2000000000) (imul_nn (2499684183/2500000000) (2499998819/2500000000) pt51.2 hd11.1 (by norm_num)) (imul_px (-154229/10000000000) (154229/10000000000) pt51.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-148933331/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (21046783/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9998582503/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000029901/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-43253777/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (24449943/5000000000) := imul_px (-43253777/10000000000) (24449943/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1398518897/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2904280929/10000000000) := imul_nn (1398518897/5000000000) (2904280929/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2420987381/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (449497379/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1797857261/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4743650741/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (69972486351353907017/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35019789415474869049/1024000000000000000) := imul_nn (69972486351353907017/2048000000000000000) (35019789415474869049/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2883699/1048576) (2918285/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2833/1024) (17293/1048576) (by norm_num) hx12
  have hc12r : (-4682756373/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9243439539/10000000000) := cos_encl2 _ (2833/1024) (isub (-4682756373/5000000000) (-9243439539/10000000000) (imul_py (-186102177/200000000) (-1860768687/2000000000) pt52.1 hd12.1 (by norm_num)) (imul_px (-7550487/1250000000) (7550487/1250000000) pt52.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (109646421/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (152644049/400000000) := sin_encl2 _ (2833/1024) (iadd (109646421/312500000) (152644049/400000000) (imul_nn (228884019/625000000) (3662642393/10000000000) pt52.2 hd12.1 (by norm_num)) (imul_nx (-9591177/625000000) (9591177/625000000) pt52.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4682756373/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9243439539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (109646421/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (152644049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2600632137/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-246898419/1000000000) := imul_px (-2600632137/10000000000) (-246898419/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (93719323/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (211932347/2000000000) := imul_nn (93719323/1000000000) (211932347/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-44911189/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (563497421/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (566613469/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1450828119/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72226408956733007241/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3614783129471802599/102400000000000000) := imul_nn (72226408956733007241/2048000000000000000) (3614783129471802599/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (504713/131072) (509175/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7921/2048) (2231/131072) (by norm_num) hx13
  have hc13r : (-1897704657/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7363712589/10000000000) := cos_encl2 _ (7921/2048) (isub (-1897704657/2500000000) (-7363712589/10000000000) (imul_py (-1869451807/2500000000) (-7476723989/10000000000) pt53.1 hd13.1 (by norm_num)) (imul_nx (-565057/50000000) (565057/50000000) pt53.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6766738837/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25434433/39062500) := sin_encl2 _ (7921/2048) (iadd (-6766738837/10000000000) (-25434433/39062500) (imul_py (-331972887/500000000) (-1327699189/2000000000) pt53.2 hd13.1 (by norm_num)) (imul_nx (-127281097/10000000000) (127281097/10000000000) pt53.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1897704657/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7363712589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6766738837/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-25434433/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-202260837/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-377002483/2000000000) := imul_px (-202260837/1000000000) (-377002483/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-901514269/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-83339217/500000000) := imul_px (-901514269/5000000000) (-83339217/500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1101126563/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-758017573/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1364939607/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (517066017/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (928915191807620461/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4649029368285053767/128000000000000000) := imul_nn (928915191807620461/25600000000000000) (4649029368285053767/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5106347/1048576) (5142869/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10009/2048) (18261/1048576) (by norm_num) hx14
  have hc14r : (783764897/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1910785747/10000000000) := cos_encl2 _ (10009/2048) (isub (783764897/5000000000) (1910785747/10000000000) (imul_nn (347805179/2000000000) (869644823/5000000000) pt54.1 hd14.1 (by norm_num)) (imul_nx (-171496101/10000000000) (171496101/10000000000) pt54.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4938935913/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-613487431/625000000) := sin_encl2 _ (10009/2048) (iadd (-4938935913/5000000000) (-613487431/625000000) (imul_py (-1969516403/2000000000) (-9846088707/10000000000) pt54.2 hd14.1 (by norm_num)) (imul_px (-30289811/10000000000) (30289811/10000000000) pt54.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (783764897/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1910785747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4938935913/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-613487431/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (192887911/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (490049587/10000000000) := imul_nn (192887911/5000000000) (490049587/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-506665597/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-603927579/2500000000) := imul_px (-506665597/2000000000) (-603927579/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-227059663/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-133983993/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (196551229/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (86040891/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76255985612810690089/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149080279234945487/4000000000000000) := imul_nn (76255985612810690089/2048000000000000000) (149080279234945487/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3050537/524288) (3069399/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (11953/2048) (9431/524288) (by norm_num) hx15
  have hc15r : (2234835593/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9096235877/10000000000) := cos_encl2 _ (11953/2048) (isub (2234835593/2500000000) (9096235877/10000000000) (imul_nn (9017059581/10000000000) (2254629667/2500000000) pt55.1 hd15.1 (by norm_num)) (imul_nx (-77717209/10000000000) (77717209/10000000000) pt55.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1120670191/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25984549/62500000) := sin_encl2 _ (11953/2048) (iadd (-1120670191/2500000000) (-25984549/62500000) (imul_py (-4320453801/10000000000) (-4319754803/10000000000) pt55.2 hd15.1 (by norm_num)) (imul_px (-162226963/10000000000) (162226963/10000000000) pt55.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2234835593/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9096235877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1120670191/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-25984549/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (132552171/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (18010673/80000000) := imul_nn (132552171/625000000) (18010673/80000000) hp15 hc15 (by norm_num)
  have hi15 : (-1109471249/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-197272441/2000000000) := imul_px (-1109471249/10000000000) (-197272441/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (38044679/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1983366139/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-45646001/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (146891123/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp57 rp58 h1 h2
  have hx16r : (39036662914761775939/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9768523215634461717/256000000000000000) := imul_nn (39036662914761775939/1024000000000000000) (9768523215634461717/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (221577/524288) (240759/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (903/2048) (9591/524288) (by norm_num) hx16
  have hc16r : (896401899/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4560836729/5000000000) := cos_encl2 _ (903/2048) (isub (896401899/1000000000) (4560836729/5000000000) (imul_nn (4521044809/5000000000) (904360283/1000000000) pt56.1 hd16.1 (by norm_num)) (imul_px (-19517657/2500000000) (19517657/2500000000) pt56.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2050773017/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4433136263/10000000000) := sin_encl2 _ (903/2048) (iadd (2050773017/5000000000) (4433136263/10000000000) (imul_nn (533373013/1250000000) (4267698193/10000000000) pt56.2 hd16.1 (by norm_num)) (imul_px (-16543807/1000000000) (16543807/1000000000) pt56.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (896401899/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4560836729/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2050773017/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4433136263/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (2055008957/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (272967199/1250000000) := imul_nn (2055008957/10000000000) (272967199/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (940282907/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1061297179/10000000000) := imul_nn (940282907/10000000000) (1061297179/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2359366389/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4167103731/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (27362887/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (897876397/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-201844087/1000000000) (-552976497/5000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (75245267/2000000000) (24714398561/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (2055008957/625000000) (272967199/78125000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (31237928777/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (58548247039/10000000000) := iadd (31237928777/10000000000) (58548247039/10000000000) (iadd (-328442907/2000000000) (23608445567/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16220067907/5000000000) (28675289493/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-5436361/62500000) (-12826353/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (940282907/625000000) (1061297179/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (15472207303/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (21587935117/5000000000) := isub (15472207303/10000000000) (21587935117/5000000000) (isub (32452962167/10000000000) (29110198373/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1057747897/10000000000) (-120410681/1250000000) hM hr16 (by norm_num)
  have u2 := imul_nn (50501683/39062500) (14606309711/10000000000) hT hi16 (by norm_num)
  have hY := iadd (11870682951/10000000000) (13643024263/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3531921217/1250000000) (15027057561/5000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-257032911/5000000000) (-110189403/2500000000) hM hi16 (by norm_num)
  have hYI := isub (7174031837/2500000000) (1910511309/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-474172766209/2500000000) (-1892907717227/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1074180603/2500000000) (8601684571/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-41418755787/1000000000) (-388994231367/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (50501683/1250000000) (912894357/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-206891772203/5000000000) (-38808133701/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (55186269/625000000) (469595549/2500000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-40259057531/2000000000) (-177986877103/10000000000) hw hi16 (by norm_num)
  have hZI := isub (178869857407/10000000000) (203173669851/10000000000) g3 g4 (by norm_num)
  have hPR2 : (22261294017/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (50591648601/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1119730671/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (14943001379/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (22261294017/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1119730671/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (33/64) (17/32) (14093/1024) (2008241/8388608) (22261294017/10000000000) (1119730671/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (14093/1024) ≤ t) (h4 : t ≤ (28213/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14093/1024) ≤ t ∧ t ≤ (28213/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp60 rp61 h1 h2
  have hx2r : (4884261607809092151/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9777880702581404821/1024000000000000000) := imul_nn (4884261607809092151/512000000000000000) (9777880702581404821/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1707059/524288) (1712077/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3339/1024) (2509/524288) (by norm_num) hx2
  have hc2r : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4961649359/5000000000) := cos_encl2 _ (3339/1024) (isub (-1986957869/2000000000) (-4961649359/5000000000) (imul_py (-124113761/125000000) (-9928987183/10000000000) pt59.1 hd2.1 (by norm_num)) (imul_nx (-1137693/2000000000) (1137693/2000000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1141148441/10000000000) := sin_encl2 _ (3339/1024) (iadd (-309048557/2500000000) (-1141148441/10000000000) (imul_py (-1188678141/10000000000) (-74291533/625000000) pt59.2 hd2.1 (by norm_num)) (imul_nx (-47516087/10000000000) (47516087/10000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4961649359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1141148441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1756239643/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6941245369/10000000000) := imul_px (-1756239643/2500000000) (-6941245369/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-109265191/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-159644319/2000000000) := imul_px (-109265191/1250000000) (-159644319/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (743760357/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3058754631/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-109265191/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-159644319/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp63 rp64 h1 h2
  have hx3r : (7741371492093269777/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30995148500218468787/2048000000000000000) := imul_nn (7741371492093269777/512000000000000000) (30995148500218468787/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2677131/1048576) (2692725/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1311/512) (7797/1048576) (by norm_num) hx3
  have hc3r : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4158922371/5000000000) := cos_encl2 _ (1311/512) (isub (-839970579/1000000000) (-4158922371/5000000000) (imul_py (-835889081/1000000000) (-4179329861/5000000000) pt62.1 hd3.1 (by norm_num)) (imul_px (-2040749/500000000) (2040749/500000000) pt62.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2775569473/5000000000) := sin_encl2 _ (1311/512) (iadd (5426677141/10000000000) (2775569473/5000000000) (imul_nn (548883217/1000000000) (5488983917/10000000000) pt62.2 hd3.1 (by norm_num)) (imul_nx (-62155029/10000000000) (62155029/10000000000) pt62.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4158922371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2775569473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2424786907/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4720576651/10000000000) := imul_px (-2424786907/5000000000) (-4720576651/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (769942401/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1281981/4000000) := imul_nn (769942401/2500000000) (1281981/4000000) hp3 hs3 (by norm_num)
  have hS3 : (-937266193/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-83091101/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (551412019/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (481346181/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp66 rp67 h1 h2
  have hx4r : (9768523215624737547/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1955576140515028307/102400000000000000) := imul_nn (9768523215624737547/512000000000000000) (1955576140515028307/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (240741/1048576) (259995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (489/2048) (9627/1048576) (by norm_num) hx4
  have hc4r : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2434502759/2500000000) := cos_encl2 _ (489/2048) (isub (9694173967/10000000000) (2434502759/2500000000) (imul_nn (9715887751/10000000000) (2429074313/2500000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-2714223/1250000000) (2714223/1250000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (613569501/2500000000) := sin_encl2 _ (489/2048) (iadd (2275767233/10000000000) (613569501/2500000000) (imul_nn (2364972779/10000000000) (1182536229/5000000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-44602773/5000000000) (44602773/5000000000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2434502759/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (613569501/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4743222501/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4869006679/10000000000) := imul_nn (4743222501/10000000000) (4869006679/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1113500787/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (245427859/2000000000) := imul_nn (1113500787/10000000000) (245427859/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (573738023/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3207184659/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3319148863/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (18169351/50000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp69 rp70 h1 h2
  have hx5r : (22681808499920622531/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4540707182352837287/204800000000000000) := imul_nn (22681808499920622531/1024000000000000000) (4540707182352837287/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3460511/1048576) (3483233/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6781/2048) (11361/1048576) (by norm_num) hx5
  have hc5r : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9837939921/10000000000) := cos_encl2 _ (6781/2048) (isub (-493753009/500000000) (-9837939921/10000000000) (imul_py (-394271573/400000000) (-1232026347/1250000000) pt68.1 hd5.1 (by norm_num)) (imul_nx (-3654171/2000000000) (3654171/2000000000) pt68.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1579434343/10000000000) := sin_encl2 _ (6781/2048) (iadd (-448280979/2500000000) (-1579434343/10000000000) (imul_py (-84316431/500000000) (-1686229639/10000000000) pt68.2 hd5.1 (by norm_num)) (imul_nx (-3337353/312500000) (3337353/312500000) pt68.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9837939921/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1579434343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2208131441/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4290398371/10000000000) := imul_px (-2208131441/5000000000) (-4290398371/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-160381941/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-688803/10000000) := imul_px (-160381941/2000000000) (-688803/10000000) hp5 hs5 (by norm_num)
  have hS5 : (-1547572767/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-67700857/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1258619579/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1840667/6250000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp72 rp73 h1 h2
  have hx6r : (25251266199817816253/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10110181981071245057/409600000000000000) := imul_nn (25251266199817816253/1024000000000000000) (10110181981071245057/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3046051/524288) (3058525/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11923/2048) (6237/524288) (by norm_num) hx6
  have hc6r : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9007228159/10000000000) := cos_encl2 _ (11923/2048) (isub (8900669183/10000000000) (9007228159/10000000000) (imul_nn (8953631873/10000000000) (8954265469/10000000000) pt71.1 hd6.1 (by norm_num)) (imul_nx (-5296269/1000000000) (5296269/1000000000) pt71.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4345256593/10000000000) := sin_encl2 _ (11923/2048) (iadd (-2279306947/5000000000) (-4345256593/10000000000) (imul_py (-4452092757/10000000000) (-445177773/1000000000) pt71.2 hd6.1 (by norm_num)) (imul_px (-106521137/10000000000) (106521137/10000000000) pt71.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9007228159/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4345256593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1766681569/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1838593353/5000000000) := imul_nn (1766681569/5000000000) (1838593353/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1861046941/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-862483997/5000000000) := imul_px (-1861046941/10000000000) (-862483997/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1985790371/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1296986497/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (656192217/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (610049603/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp75 rp76 h1 h2
  have hx7r : (27423711730623363247/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13724990758830670863/512000000000000000) := imul_nn (27423711730623363247/1024000000000000000) (13724990758830670863/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (54009/32768) (54855/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1701/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-386749263/5000000000) := cos_encl2 _ (1701/1024) (isub (-515349833/5000000000) (-386749263/5000000000) (imul_py (-22553417/250000000) (-112757689/1250000000) pt74.1 hd7.1 (by norm_num)) (imul_px (-64281493/5000000000) (64281493/5000000000) pt74.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9970869963/10000000000) := sin_encl2 _ (1701/1024) (iadd (4973374453/5000000000) (9970869963/10000000000) (imul_nn (9958394531/10000000000) (4979612169/5000000000) pt74.2 hd7.1 (by norm_num)) (imul_nx (-18633/16000000) (18633/16000000) pt74.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-386749263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9970869963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-97392001/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-283599627/10000000000) := imul_px (-97392001/2500000000) (-283599627/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (455866137/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (753727207/2000000000) := imul_nn (455866137/1250000000) (753727207/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1596222367/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2310373367/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4303121313/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4988735241/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp78 rp79 h1 h2
  have hx8r : (29305569646880751793/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58667284215438350851/2048000000000000000) := imul_nn (29305569646880751793/1024000000000000000) (58667284215438350851/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1827471/524288) (1842033/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7167/2048) (7281/524288) (by norm_num) hx8
  have hc8r : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9316724191/10000000000) := cos_encl2 _ (7167/2048) (isub (-9414929749/10000000000) (-9316724191/10000000000) (imul_py (-4683139283/5000000000) (-4682687687/5000000000) pt77.1 hd8.1 (by norm_num)) (imul_nx (-48651183/10000000000) (48651183/10000000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-843212047/2500000000) := sin_encl2 _ (7167/2048) (iadd (-29066661/80000000) (-843212047/2500000000) (imul_py (-3503259317/10000000000) (-437865187/1250000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-32518327/2500000000) (32518327/2500000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9316724191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-843212047/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3328681681/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3188653199/10000000000) := imul_px (-3328681681/10000000000) (-3188653199/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1284577589/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-230871773/2000000000) := imul_px (-1284577589/10000000000) (-230871773/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-866229657/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-109784979/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (754635931/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (479297047/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9r : (7741371492096539353/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61990297000411912643/2048000000000000000) := imul_nn (7741371492096539353/256000000000000000) (61990297000411912643/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5355065/1048576) (5385671/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10489/2048) (15303/1048576) (by norm_num) hx9
  have hc9r : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2056291757/5000000000) := cos_encl2 _ (10489/2048) (isub (76887507/200000000) (2056291757/5000000000) (imul_nn (3978267579/10000000000) (795738257/2000000000) pt80.1 hd9.1 (by norm_num)) (imul_nx (-133892229/10000000000) (133892229/10000000000) pt80.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9115379467/10000000000) := sin_encl2 _ (10489/2048) (iadd (-9232487149/10000000000) (-9115379467/10000000000) (imul_py (-9174421817/10000000000) (-9173444799/10000000000) pt80.2 hd9.1 (by norm_num)) (imul_px (-14516333/2500000000) (14516333/2500000000) pt80.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2056291757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9115379467/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (619104997/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (685430913/5000000000) := imul_nn (619104997/5000000000) (685430913/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-96171787/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2935913621/10000000000) := imul_px (-96171787/312500000) (-2935913621/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-12356233/250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (246290997/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2947673/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (179692551/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp84 rp85 h1 h2
  have hx10r : (3245033171555189923/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32481416614333092897/1024000000000000000) := imul_nn (3245033171555189923/102400000000000000) (32481416614333092897/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (287149/1048576) (319059/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (37/128) (15955/1048576) (by norm_num) hx10
  have hc10r : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925697753/2000000000) := cos_encl2 _ (37/128) (isub (9540632339/10000000000) (1925697753/2000000000) (imul_nn (4792002879/5000000000) (4792557673/5000000000) pt83.1 hd10.1 (by norm_num)) (imul_px (-43373419/10000000000) (43373419/10000000000) pt83.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (599276673/2000000000) := sin_encl2 _ (37/128) (iadd (2704361571/10000000000) (599276673/2000000000) (imul_nn (712551869/2500000000) (142526873/500000000) pt83.2 hd10.1 (by norm_num)) (imul_px (-29169181/2000000000) (29169181/2000000000) pt83.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925697753/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (599276673/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2910395063/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3044796907/10000000000) := imul_nn (2910395063/10000000000) (3044796907/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (824972631/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (473770029/5000000000) := imul_nn (824972631/10000000000) (473770029/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2416145743/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3537378901/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (766019171/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1846002813/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp87 rp88 h1 h2
  have hx11r : (16896769039767118681/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67651819331485607019/2048000000000000000) := imul_nn (16896769039767118681/512000000000000000) (67651819331485607019/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (12989/8192) (13251/8192) hx11r (by norm_num)
  have hd11 := dtrig _ (205/128) (131/8192) (by norm_num) hx11
  have hc11r : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18467179/1250000000) := cos_encl2 _ (205/128) (isub (-467449631/10000000000) (-18467179/1250000000) (imul_py (-153806599/5000000000) (-61514773/2000000000) pt86.1 hd11.1 (by norm_num)) (imul_px (-159836433/10000000000) (159836433/10000000000) pt86.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000037339/2000000000) := sin_encl2 _ (205/128) (iadd (1248633811/1250000000) (2000037339/2000000000) (imul_nn (2498497399/2500000000) (9995267587/10000000000) pt86.2 hd11.1 (by norm_num)) (imul_nx (-1229777/2500000000) (1229777/2500000000) pt86.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-18467179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000037339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-8808839/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-8581283/2000000000) := imul_px (-8808839/625000000) (-8581283/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2901060341/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (753792739/2500000000) := imul_nn (2901060341/10000000000) (753792739/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2275204319/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1747236243/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (458384939/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4861173769/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp90 rp91 h1 h2
  have hx12r : (35019789415449078859/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70106671310494038209/2048000000000000000) := imul_nn (35019789415449078859/1024000000000000000) (70106671310494038209/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (729489/262144) (738159/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5733/2048) (4335/262144) (by norm_num) hx12
  have hc12r : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4681570359/5000000000) := cos_encl2 _ (5733/2048) (isub (-592214611/625000000) (-4681570359/5000000000) (imul_py (-588745703/625000000) (-4709321623/5000000000) pt89.1 hd12.1 (by norm_num)) (imul_px (-867227/156250000) (867227/156250000) pt89.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3512096389/10000000000) := sin_encl2 _ (5733/2048) (iadd (3200088079/10000000000) (3512096389/10000000000) (imul_nn (419482847/1250000000) (839080423/2500000000) pt89.2 hd12.1 (by norm_num)) (imul_nx (-155774697/10000000000) (155774697/10000000000) pt89.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4681570359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3512096389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1367661883/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2599970677/10000000000) := imul_px (-1367661883/5000000000) (-2599970677/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (888605161/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (253463877/2500000000) := imul_nn (888605161/10000000000) (253463877/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-460119447/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (894501809/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4555684673/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5875029277/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp93 rp94 h1 h2
  have hx13r : (36147831294692221707/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7236491622208753759/204800000000000000) := imul_nn (36147831294692221707/1024000000000000000) (7236491622208753759/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2036451/524288) (2054429/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (3995/1024) (8989/524288) (by norm_num) hx13
  have hc13r : (-921000231/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7130758987/10000000000) := cos_encl2 _ (3995/1024) (isub (-921000231/1250000000) (-7130758987/10000000000) (imul_py (-906239151/1250000000) (-7248847627/10000000000) pt92.1 hd13.1 (by norm_num)) (imul_nx (-369027/31250000) (369027/31250000) pt92.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7011880917/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6762266791/10000000000) := sin_encl2 _ (3995/1024) (iadd (-7011880917/10000000000) (-6762266791/10000000000) (imul_py (-6887580017/10000000000) (-6886567691/10000000000) pt92.2 hd13.1 (by norm_num)) (imul_nx (-1243009/100000000) (1243009/100000000) pt92.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-921000231/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7130758987/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7011880917/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6762266791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-510879283/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1900021247/10000000000) := imul_px (-510879283/2500000000) (-1900021247/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-243093363/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-72073397/400000000) := imul_px (-243093363/1250000000) (-72073397/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-2503636579/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-502759719/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2610937769/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (254574647/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp96 rp97 h1 h2
  have hx14r : (464902936828182647/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9306965555057562047/256000000000000000) := imul_nn (464902936828182647/12800000000000000) (9306965555057562047/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (642821/131072) (647419/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (315/64) (2299/131072) (by norm_num) hx14
  have hc14r : (1907686767/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (450227403/2000000000) := cos_encl2 _ (315/64) (isub (1907686767/10000000000) (450227403/2000000000) (imul_nn (415850389/2000000000) (2079571837/10000000000) pt95.1 hd14.1 (by norm_num)) (imul_nx (-85782589/5000000000) (85782589/5000000000) pt95.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-306807967/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2435849757/2500000000) := sin_encl2 _ (315/64) (iadd (-306807967/312500000) (-2435849757/2500000000) (imul_py (-9781379299/10000000000) (-9779874673/10000000000) pt95.2 hd14.1 (by norm_num)) (imul_px (-7295129/2000000000) (7295129/2000000000) pt95.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1907686767/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (450227403/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-306807967/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2435849757/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (244627119/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (601641999/10000000000) := imul_nn (244627119/5000000000) (601641999/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-32799169/125000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-31235469/125000000) := imul_px (-32799169/125000000) (-31235469/125000000) hp14 hs14 (by norm_num)
  have hS14 : (-2014382341/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-403877439/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-12995751/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (49198651/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp99 rp100 h1 h2
  have hx15r : (38164551484120212203/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (298446173139538567/8000000000000000) := imul_nn (38164551484120212203/1024000000000000000) (298446173139538567/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3069255/524288) (3088057/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6013/1024) (9401/524288) (by norm_num) hx15
  have hc15r : (4546813257/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2309603987/2500000000) := cos_encl2 _ (6013/1024) (isub (4546813257/5000000000) (2309603987/2500000000) (imul_nn (4582642203/5000000000) (1145844757/1250000000) pt98.1 hd15.1 (by norm_num)) (imul_nx (-17914473/2500000000) (17914473/2500000000) pt98.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2080342823/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1915652601/5000000000) := sin_encl2 _ (6013/1024) (iadd (-2080342823/5000000000) (-1915652601/5000000000) (imul_py (-3996316649/10000000000) (-3995674199/10000000000) pt98.2 hd15.1 (by norm_num)) (imul_px (-164368997/10000000000) (164368997/10000000000) pt98.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4546813257/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2309603987/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2080342823/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1915652601/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (281335699/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1192675047/5000000000) := imul_nn (281335699/1250000000) (1192675047/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-33571407/312500000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-948253527/10000000000) := imul_px (-33571407/312500000) (-948253527/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (236303251/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (396294531/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-43491231/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (125220661/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp102 rp103 h1 h2
  have hx16r : (19537046431256000153/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19555761405144047997/512000000000000000) := imul_nn (19537046431256000153/512000000000000000) (19555761405144047997/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (240741/524288) (259995/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (489/1024) (9627/524288) (by norm_num) hx16
  have hc16r : (8795398193/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8965677487/10000000000) := cos_encl2 _ (489/1024) (isub (8795398193/10000000000) (8965677487/10000000000) (imul_nn (355191569/400000000) (1776257291/2000000000) pt101.1 hd16.1 (by norm_num)) (imul_px (-10548879/1250000000) (10548879/1250000000) pt101.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2216048011/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4759027989/10000000000) := sin_encl2 _ (489/1024) (iadd (2216048011/5000000000) (4759027989/10000000000) (imul_nn (4595174607/10000000000) (1148987351/2500000000) pt101.2 hd16.1 (by norm_num)) (imul_px (-32615717/2000000000) (32615717/2000000000) pt101.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (8795398193/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8965677487/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2216048011/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4759027989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (42112487/200000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2241420441/10000000000) := imul_nn (42112487/200000000) (2241420441/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (530523411/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (237951513/2000000000) := imul_nn (530523411/5000000000) (237951513/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2341927601/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (527861637/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-26233953/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (181586087/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp105 rp106 h1 h2
  have hx17r : (9982118914442751167/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (79933448075883272643/2048000000000000000) := imul_nn (9982118914442751167/256000000000000000) (79933448075883272643/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (677969/524288) (697775/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (2687/2048) (9903/524288) (by norm_num) hx17
  have hc17r : (1188003247/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (548330679/2000000000) := cos_encl2 _ (2687/2048) (isub (1188003247/5000000000) (548330679/2000000000) (imul_nn (639650423/2500000000) (2559058197/10000000000) pt104.1 hd17.1 (by norm_num)) (imul_px (-91297599/5000000000) (91297599/5000000000) pt104.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9616956003/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9715353883/10000000000) := sin_encl2 _ (2687/2048) (iadd (9616956003/10000000000) (9715353883/10000000000) (imul_nn (4832646353/5000000000) (483350859/500000000) pt104.2 hd17.1 (by norm_num)) (imul_px (-48336703/10000000000) (48336703/10000000000) pt104.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1188003247/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (548330679/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9616956003/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9715353883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (551311523/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (332474509/5000000000) := imul_nn (551311523/10000000000) (332474509/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (223144957/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (471264167/2000000000) := imul_nn (223144957/1000000000) (471264167/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (723309781/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2443921057/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2205215617/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (834436341/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp108 rp109 h1 h2
  have hx18r : (5091751148002173979/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4077302920277487689/102400000000000000) := imul_nn (5091751148002173979/128000000000000000) (4077302920277487689/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2180969/1048576) (2221207/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4299/2048) (20119/1048576) (by norm_num) hx18
  have hc18r : (-5206581121/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1218558899/2500000000) := cos_encl2 _ (4299/2048) (isub (-5206581121/10000000000) (-1218558899/2500000000) (imul_py (-630109037/1250000000) (-5039944421/10000000000) pt107.1 hd18.1 (by norm_num)) (imul_px (-6628353/400000000) (6628353/400000000) pt107.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1707643729/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (436662327/500000000) := sin_encl2 _ (4299/2048) (iadd (1707643729/2000000000) (436662327/500000000) (imul_nn (8634937729/10000000000) (269891483/312500000) pt107.2 hd18.1 (by norm_num)) (imul_nx (-24179771/2500000000) (24179771/2500000000) pt107.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-5206581121/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1218558899/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1707643729/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (436662327/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1227203643/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-219627317/2000000000) := imul_px (-1227203643/10000000000) (-219627317/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (1923610397/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (205844713/1000000000) := imul_nn (1923610397/10000000000) (205844713/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (1666035481/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (3789705529/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2064413007/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1246125767/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-378970553/2000000000) (-50436621/625000000) hM hS18 (by norm_num)
  have e2 := imul_nn (56823774429/10000000000) (85832388341/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-11044832787/5000000000) (-1976645853/1000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (3283925609/1000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (522071551/80000000) := iadd (3283925609/1000000000) (522071551/80000000) (iadd (858264401/156250000) (17005080481/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1433071169/625000000) (26103262229/5000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-1557657209/5000000000) (-19999001/100000000) hM hI18 (by norm_num)
  have f3 := icmul (17312493573/5000000000) (1852602417/500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-23677753/19531250) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (2069685173/1000000000) := isub (-23677753/19531250) (2069685173/1000000000) (isub (6232259701/2500000000) (13830459719/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (132977477/2500000000) (306800911/5000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (26474063793/10000000000) (14178459199/5000000000) hT hi18 (by norm_num)
  have hY := iadd (27005973701/10000000000) (1448526011/500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-845290439/500000000) (-1511331923/1000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-205844713/2000000000) (-465874393/5000000000) hM hi18 (by norm_num)
  have hYI := isub (-7987029997/5000000000) (-2816819133/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1900326521397/10000000000) (-1896539697647/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (4304962159/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (208265962689/10000000000) (46641752599/2000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (0) (886153701/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (208265962689/10000000000) (29261864587/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-21132261/400000000) (0) hwi hr18 (by norm_num)
  have g4 := imul_py (-97793041851/2500000000) (-364820348071/10000000000) hw hi18 (by norm_num)
  have hZI := isub (182146020773/5000000000) (97793041851/2500000000) g3 g4 (by norm_num)
  have hPR2 : (19318190251/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (13209932447/2500000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-135776979/400000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (1905928999/625000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19318190251/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 18 σ t (1/2) (33/64) (28213/2048) (1977215/8388608) (19318190251/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28213/2048) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28213/2048) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp60 rp61 h1 h2
  have hx2r : (9777880702555730991/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (9777880702555730991/1024000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (427999/131072) (429217/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6697/2048) (609/131072) (by norm_num) hx2
  have hc2r : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911588207/10000000000) := cos_encl2 _ (6697/2048) (isub (-4961798341/5000000000) (-9911588207/10000000000) (imul_py (-9917645971/10000000000) (-4958769459/5000000000) pt110.1 hd2.1 (by norm_num)) (imul_nx (-5950711/10000000000) (5950711/10000000000) pt110.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1234647149/10000000000) := sin_encl2 _ (6697/2048) (iadd (-1326821719/10000000000) (-1234647149/10000000000) (imul_py (-1280741347/10000000000) (-1280727521/10000000000) pt110.2 hd2.1 (by norm_num)) (imul_nx (-11520093/2500000000) (11520093/2500000000) pt110.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9911588207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1234647149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3508522081/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6933053987/10000000000) := imul_px (-3508522081/5000000000) (-6933053987/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-938204857/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-863622979/10000000000) := imul_px (-938204857/10000000000) (-863622979/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1491477919/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3066946013/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-938204857/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-863622979/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp63 rp64 h1 h2
  have hx3r : (15497574250083546457/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (15497574250083546457/1024000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (336583/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2637/1024) (953/131072) (by norm_num) hx3
  have hc3r : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4199579137/5000000000) := cos_encl2 _ (2637/1024) (isub (-847741103/1000000000) (-4199579137/5000000000) (imul_py (-527399761/625000000) (-1054771641/1250000000) pt111.1 hd3.1 (by norm_num)) (imul_px (-19507427/5000000000) (19507427/5000000000) pt111.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2713654357/5000000000) := sin_encl2 _ (2637/1024) (iadd (1326114719/2500000000) (2713654357/5000000000) (imul_nn (5365812877/10000000000) (5365954713/10000000000) pt111.2 hd3.1 (by norm_num)) (imul_nx (-61354001/10000000000) (61354001/10000000000) pt111.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4199579137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2713654357/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4894436969/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4766724033/10000000000) := imul_px (-4894436969/10000000000) (-4766724033/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3010407803/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1566729531/5000000000) := imul_nn (3010407803/10000000000) (1566729531/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1911481131/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-84988901/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1036101473/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2269836083/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp66 rp67 h1 h2
  have hx4r : (19555761405124581027/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (19555761405124581027/1024000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (64887/262144) (69769/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (263/1024) (2441/262144) (by norm_num) hx4
  have hc4r : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (605977453/625000000) := cos_encl2 _ (263/1024) (isub (9647912603/10000000000) (605977453/625000000) (imul_nn (9671566267/10000000000) (604499099/625000000) pt112.1 hd4.1 (by norm_num)) (imul_px (-739177/312500000) (739177/312500000) pt112.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (657569479/2500000000) := sin_encl2 _ (263/1024) (iadd (2450042993/10000000000) (657569479/2500000000) (imul_nn (254010539/1000000000) (2540215519/10000000000) pt112.2 hd4.1 (by norm_num)) (imul_px (-90062397/10000000000) (90062397/10000000000) pt112.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (605977453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (657569479/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1180146867/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (242391039/500000000) := imul_nn (1180146867/2500000000) (242391039/500000000) hp4 hc4 (by norm_num)
  have hi4 : (1198771457/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (164392409/1250000000) := imul_nn (1198771457/10000000000) (164392409/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (2809106337/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (78701069/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3270974403/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (716995071/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp69 rp70 h1 h2
  have hx5r : (45407071823476940571/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (45407071823476940571/2048000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1741613/524288) (1752787/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6825/2048) (5587/524288) (by norm_num) hx5
  have hc5r : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898753853/5000000000) := cos_encl2 _ (6825/2048) (isub (-4919255053/5000000000) (-4898753853/5000000000) (imul_py (-9818287643/10000000000) (-9817730169/10000000000) pt113.1 hd5.1 (by norm_num)) (imul_nx (-20222463/10000000000) (20222463/10000000000) pt113.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1792955189/10000000000) := sin_encl2 _ (6825/2048) (iadd (-2002317293/10000000000) (-1792955189/10000000000) (imul_py (-474422529/2500000000) (-948791183/5000000000) pt113.2 hd5.1 (by norm_num)) (imul_nx (-104627177/10000000000) (104627177/10000000000) pt113.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4898753853/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1792955189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2199958593/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4272765583/10000000000) := imul_px (-2199958593/5000000000) (-4272765583/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-111932983/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-39096051/500000000) := imul_px (-111932983/1250000000) (-39096051/500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1590810849/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1124722823/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2375510539/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (560610867/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp72 rp73 h1 h2
  have hx6r : (50550909905304764773/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (50550909905304764773/2048000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (382291/65536) (383853/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (11971/2048) (781/65536) (by norm_num) hx6
  have hc6r : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1821336671/2000000000) := cos_encl2 _ (11971/2048) (isub (225123969/250000000) (1821336671/2000000000) (imul_nn (2263874881/2500000000) (9056142591/10000000000) pt114.1 hd6.1 (by norm_num)) (imul_nx (-12635191/2500000000) (12635191/2500000000) pt114.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1033199847/2500000000) := sin_encl2 _ (11971/2048) (iadd (-543618339/1250000000) (-1033199847/2500000000) (imul_py (-2120511813/5000000000) (-2120361237/5000000000) pt114.2 hd6.1 (by norm_num)) (imul_px (-53961543/5000000000) (53961543/5000000000) pt114.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1821336671/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1033199847/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3574763727/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3717789133/10000000000) := imul_nn (3574763727/10000000000) (3717789133/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-443862661/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-820313659/5000000000) := imul_px (-443862661/2500000000) (-820313659/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (991976439/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (259306631/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (120011979/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1162427017/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp75 rp76 h1 h2
  have hx7r : (54899963035271194727/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (54899963035271194727/2048000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (877399/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1727/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1025286017/10000000000) := cos_encl2 _ (1727/1024) (isub (-256799093/2000000000) (-1025286017/10000000000) (imul_py (-57734483/500000000) (-577295911/5000000000) pt115.1 hd7.1 (by norm_num)) (imul_px (-25861161/2000000000) (25861161/2000000000) pt115.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9948142233/10000000000) := sin_encl2 _ (1727/1024) (iadd (99172379/100000000) (9948142233/10000000000) (imul_nn (9932269251/10000000000) (4966555441/5000000000) pt115.2 hd7.1 (by norm_num)) (imul_nx (-15031351/10000000000) (15031351/10000000000) pt115.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1025286017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9948142233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-485304853/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-23494771/625000000) := imul_px (-485304853/10000000000) (-23494771/625000000) hp7 hc7 (by norm_num)
  have hi7 : (3636109023/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1880022879/5000000000) := imul_nn (3636109023/10000000000) (1880022879/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (59945921/400000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1108574987/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2118084459/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (196898911/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp78 rp79 h1 h2
  have hx8r : (58667284215386833913/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (58667284215386833913/2048000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3684057/1048576) (3713319/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (903/256) (14631/1048576) (by norm_num) hx8
  have hc8r : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9211759307/10000000000) := cos_encl2 _ (903/256) (isub (-9317660569/10000000000) (-9211759307/10000000000) (imul_py (-4632580451/5000000000) (-4632129487/5000000000) pt116.1 hd8.1 (by norm_num)) (imul_nx (-52499667/10000000000) (52499667/10000000000) pt116.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3632906461/10000000000) := sin_encl2 _ (903/256) (iadd (-486478773/1250000000) (-3632906461/10000000000) (imul_py (-1881275729/5000000000) (-3762185187/10000000000) pt116.2 hd8.1 (by norm_num)) (imul_nx (-64639363/5000000000) (64639363/5000000000) pt116.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9211759307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3632906461/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3294291819/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1576364459/5000000000) := imul_px (-3294291819/10000000000) (-1576364459/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-687985157/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-124336393/1000000000) := imul_px (-687985157/5000000000) (-124336393/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-897821897/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-14618421/156250000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (715049651/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (735821769/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp81 rp82 h1 h2
  have hx9r : (15497574250090091873/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (15497574250090091873/512000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5385329/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2637/512) (15247/1048576) (by norm_num) hx9
  have hc9r : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1093246621/2500000000) := cos_encl2 _ (2637/512) (isub (64205893/156250000) (1093246621/2500000000) (imul_nn (4240857631/10000000000) (848261201/2000000000) pt117.1 hd9.1 (by norm_num)) (imul_nx (-131680479/10000000000) (131680479/10000000000) pt117.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4496690771/5000000000) := sin_encl2 _ (2637/512) (iadd (-9117681787/10000000000) (-4496690771/5000000000) (imul_py (-4528005173/5000000000) (-9055052983/10000000000) pt117.2 hd9.1 (by norm_num)) (imul_px (-61671441/10000000000) (61671441/10000000000) pt117.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1093246621/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4496690771/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (661749147/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1457662857/10000000000) := imul_nn (661749147/5000000000) (1457662857/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-379903589/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1448310049/5000000000) := imul_px (-379903589/1250000000) (-1448310049/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-944291/20000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (522083913/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-44757527/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (782488747/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp84 rp85 h1 h2
  have hx10r : (6496283322861461243/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (6496283322861461243/204800000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159437/524288) (175411/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (327/1024) (7987/524288) (by norm_num) hx10
  have hc10r : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9542266019/10000000000) := cos_encl2 _ (327/1024) (isub (2361378571/2500000000) (9542266019/10000000000) (imul_nn (296666853/312500000) (9494441007/10000000000) pt118.1 hd10.1 (by norm_num)) (imul_px (-11956253/2500000000) (11956253/2500000000) pt118.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65679993/200000000) := sin_encl2 _ (327/1024) (iadd (149717943/500000000) (65679993/200000000) (imul_nn (3138997113/10000000000) (3139361397/10000000000) pt118.2 hd10.1 (by norm_num)) (imul_px (-144638253/10000000000) (144638253/10000000000) pt118.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9542266019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (65679993/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (57627581/200000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (754382717/2500000000) := imul_nn (57627581/200000000) (754382717/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (913437069/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (259623089/2500000000) := imul_nn (913437069/10000000000) (259623089/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (48184671/200000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3539614781/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (734406961/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1820981103/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp87 rp88 h1 h2
  have hx11r : (33825909665717002721/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (846457031298139839/25600000000000000) := imul_nn (33825909665717002721/1024000000000000000) (846457031298139839/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1695355/1048576) (1728901/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (209/128) (16773/1048576) (by norm_num) hx11
  have hc11r : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92006541/2000000000) := cos_encl2 _ (209/128) (isub (-389708287/5000000000) (-92006541/2000000000) (imul_py (-123952857/2000000000) (-309842497/5000000000) pt119.1 hd11.1 (by norm_num)) (imul_px (-159652289/10000000000) (159652289/10000000000) pt119.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990689871/10000000000) := sin_encl2 _ (209/128) (iadd (4984792749/5000000000) (9990689871/10000000000) (imul_nn (1995899847/2000000000) (4990388067/5000000000) pt119.2 hd11.1 (by norm_num)) (imul_nx (-9913737/10000000000) (9913737/10000000000) pt119.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-92006541/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9990689871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-47000607/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-66802143/5000000000) := imul_px (-47000607/2000000000) (-66802143/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2895401443/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (602461511/2000000000) := imul_nn (2895401443/10000000000) (602461511/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (434846103/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (681202099/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (907452101/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2416644329/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp90 rp91 h1 h2
  have hx12r : (70106671310442408419/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (877172047375479229/25600000000000000) := imul_nn (70106671310442408419/2048000000000000000) (877172047375479229/25600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (738053/262144) (746747/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (725/256) (4347/262144) (by norm_num) hx12
  have hc12r : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9472846169/10000000000) := cos_encl2 _ (725/256) (isub (-9575189807/10000000000) (-9472846169/10000000000) (imul_py (-238116819/250000000) (-595210201/625000000) pt120.1 hd12.1 (by norm_num)) (imul_px (-50517047/10000000000) (50517047/10000000000) pt120.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3204351953/10000000000) := sin_encl2 _ (725/256) (iadd (1444023769/5000000000) (3204351953/10000000000) (imul_nn (38074879/125000000) (3046409171/10000000000) pt120.2 hd12.1 (by norm_num)) (imul_nx (-78971391/5000000000) (78971391/5000000000) pt120.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9472846169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3204351953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2764120869/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-328804231/1250000000) := imul_px (-2764120869/10000000000) (-328804231/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (160391457/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (115627161/1250000000) := imul_nn (160391457/2000000000) (115627161/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-294945177/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (775576647/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4431765689/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2879152973/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp93 rp94 h1 h2
  have hx13r : (72364916222035879587/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (90542712318423779/2560000000000000) := imul_nn (72364916222035879587/2048000000000000000) (90542712318423779/2560000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2054423/524288) (2072297/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2015/512) (8937/524288) (by norm_num) hx13
  have hc13r : (-1782967343/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1721932669/2500000000) := cos_encl2 _ (2015/512) (isub (-1782967343/2500000000) (-1721932669/2500000000) (imul_py (-7010309263/10000000000) (-1401858157/2000000000) pt121.1 hd13.1 (by norm_num)) (imul_nx (-121560109/10000000000) (121560109/10000000000) pt121.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3625403137/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7010775107/10000000000) := sin_encl2 _ (2015/512) (iadd (-3625403137/5000000000) (-7010775107/10000000000) (imul_py (-7131308719/10000000000) (-3565136331/5000000000) pt121.2 hd13.1 (by norm_num)) (imul_nx (-23899511/2000000000) (23899511/2000000000) pt121.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1782967343/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1721932669/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3625403137/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7010775107/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-494506433/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-917632657/5000000000) := imul_px (-494506433/2500000000) (-917632657/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2011012911/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1868051029/10000000000) := imul_px (-2011012911/10000000000) (-1868051029/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1283958043/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1059688667/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1210376389/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3890254917/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp96 rp97 h1 h2
  have hx14r : (930696555505110127/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (116448404669312707/3200000000000000) := imul_nn (930696555505110127/25600000000000000) (116448404669312707/3200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1294835/262144) (1304077/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1269/256) (4621/262144) (by norm_num) hx14
  have hc14r : (2250687961/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (518624191/2000000000) := cos_encl2 _ (1269/256) (isub (2250687961/10000000000) (518624191/2000000000) (imul_nn (2421716299/10000000000) (2422092617/10000000000) pt122.1 hd14.1 (by norm_num)) (imul_nx (-85514169/5000000000) (85514169/5000000000) pt122.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-304529259/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1931607389/2000000000) := sin_encl2 _ (1269/256) (iadd (-304529259/312500000) (-1931607389/2000000000) (imul_py (-9702240327/10000000000) (-4850366453/5000000000) pt122.2 hd14.1 (by norm_num)) (imul_px (-42695961/10000000000) (42695961/10000000000) pt122.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2250687961/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (518624191/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-304529259/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1931607389/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (577221923/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (693041101/10000000000) := imul_nn (577221923/10000000000) (693041101/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2604445179/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1238472581/5000000000) := imul_px (-2604445179/10000000000) (-1238472581/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1990694163/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-183323783/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-183692401/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (282661951/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp99 rp100 h1 h2
  have hx15r : (76402220323670158723/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3734147347614827/100000000000000) := imul_nn (76402220323670158723/2048000000000000000) (3734147347614827/100000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3087973/524288) (3106715/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12099/2048) (9371/524288) (by norm_num) hx15
  have hc15r : (4618160503/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368896939/10000000000) := cos_encl2 _ (12099/2048) (isub (4618160503/5000000000) (9368896939/10000000000) (imul_nn (9301865933/10000000000) (2325838003/2500000000) pt123.1 hd15.1 (by norm_num)) (imul_nx (-65544927/10000000000) (65544927/10000000000) pt123.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3833388503/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-218764431/625000000) := sin_encl2 _ (12099/2048) (iadd (-3833388503/10000000000) (-218764431/625000000) (imul_py (-458387823/1250000000) (-733303363/2000000000) pt123.2 hd15.1 (by norm_num)) (imul_px (-166285919/10000000000) (166285919/10000000000) pt123.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4618160503/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9368896939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3833388503/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-218764431/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2286002683/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (15119001/62500000) := imul_nn (2286002683/10000000000) (15119001/62500000) hp15 hc15 (by norm_num)
  have hi15 : (-989777217/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-433156081/5000000000) := imul_px (-989777217/10000000000) (-433156081/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (7382713/250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1026196297/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-586734809/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (546997593/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp102 rp103 h1 h2
  have hx16r : (39111522810262224673/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (244680954737739657/6400000000000000) := imul_nn (39111522810262224673/1024000000000000000) (244680954737739657/6400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (519811/1048576) (558461/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1053/2048) (19325/1048576) (by norm_num) hx16
  have hc16r : (4307471869/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (274928091/312500000) := cos_encl2 _ (1053/2048) (isub (4307471869/5000000000) (274928091/312500000) (imul_nn (8705581973/10000000000) (8707060677/10000000000) pt124.1 hd16.1 (by norm_num)) (imul_px (-18127647/2000000000) (18127647/2000000000) pt124.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1189183357/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2539253331/5000000000) := sin_encl2 _ (1053/2048) (iadd (1189183357/2500000000) (2539253331/5000000000) (imul_nn (2458601217/5000000000) (614754707/1250000000) pt124.2 hd16.1 (by norm_num)) (imul_px (-80234503/5000000000) (80234503/5000000000) pt124.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4307471869/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (274928091/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1189183357/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2539253331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (206242343/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2199425777/10000000000) := imul_nn (206242343/1000000000) (2199425777/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (28469131/250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1269627271/10000000000) := imul_nn (28469131/250000000) (1269627271/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (47154639/200000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4251818371/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-17352189/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (56769527/312500000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp105 rp106 h1 h2
  have hx17r : (19983362018957875447/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1000124310452160183/25600000000000000) := imul_nn (19983362018957875447/512000000000000000) (1000124310452160183/25600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1395537/1048576) (1434799/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (691/512) (19631/1048576) (by norm_num) hx17
  have hc17r : (502709711/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (37133327/156250000) := cos_encl2 _ (691/512) (isub (502709711/2500000000) (37133327/156250000) (imul_nn (137093353/625000000) (548469531/2500000000) pt125.1 hd17.1 (by norm_num)) (imul_px (-45663701/2500000000) (45663701/2500000000) pt125.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4856797339/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1959490041/2000000000) := sin_encl2 _ (691/512) (iadd (4856797339/5000000000) (1959490041/2000000000) (imul_nn (1219333443/1250000000) (9756377339/10000000000) pt125.2 hd17.1 (by norm_num)) (imul_px (-20536433/5000000000) (20536433/5000000000) pt125.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (502709711/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (37133327/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4856797339/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1959490041/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (233290319/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (144098561/2500000000) := imul_nn (233290319/5000000000) (144098561/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (450774583/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2376232129/10000000000) := imul_nn (450774583/2000000000) (2376232129/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (706078147/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (965642523/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2219168537/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (4192856993/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp108 rp109 h1 h2
  have hx18r : (10193257300687244339/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (51015061526883109/1280000000000000) := imul_nn (10193257300687244339/256000000000000000) (51015061526883109/1280000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2220885/1048576) (2261163/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4377/2048) (20139/1048576) (by norm_num) hx18
  have hc18r : (-1105626867/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5203010923/10000000000) := cos_encl2 _ (4377/2048) (isub (-1105626867/2000000000) (-5203010923/10000000000) (imul_py (-2683033739/5000000000) (-268253889/500000000) pt126.1 hd18.1 (by norm_num)) (imul_px (-162066857/10000000000) (162066857/10000000000) pt126.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (833370719/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8541385413/10000000000) := sin_encl2 _ (4377/2048) (iadd (833370719/1000000000) (8541385413/10000000000) (imul_nn (1687353627/2000000000) (2109581117/2500000000) pt126.2 hd18.1 (by norm_num)) (imul_nx (-20612189/2000000000) (20612189/2000000000) pt126.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1105626867/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-5203010923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (833370719/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (8541385413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-651497253/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1172207731/10000000000) := imul_px (-651497253/5000000000) (-1172207731/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (187753517/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (2013225003/10000000000) := imul_nn (187753517/1000000000) (2013225003/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (760659041/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (914001221/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4096703707/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1551520499/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp128 rp129 h1 h2
  have hx19r : (83071456919196223287/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (129923369955758701/3200000000000000) := imul_nn (83071456919196223287/2048000000000000000) (129923369955758701/3200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3001757/1048576) (3042915/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (5903/2048) (20579/1048576) (by norm_num) hx19
  have hc19r : (-971609291/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922720287/2000000000) := cos_encl2 _ (5903/2048) (isub (-971609291/1000000000) (-1922720287/2000000000) (imul_py (-9665777907/10000000000) (-4831958219/5000000000) pt127.1 hd19.1 (by norm_num)) (imul_px (-50315003/10000000000) (50315003/10000000000) pt127.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (1186772009/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (172089523/625000000) := sin_encl2 _ (5903/2048) (iadd (1186772009/5000000000) (172089523/625000000) (imul_nn (1281620663/5000000000) (128186753/500000000) pt127.2 hd19.1 (by norm_num)) (imul_nx (-47424327/2500000000) (47424327/2500000000) pt127.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-971609291/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1922720287/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (1186772009/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (172089523/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2229026137/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2106340059/10000000000) := imul_px (-2229026137/10000000000) (-2106340059/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (52004349/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (157920287/2500000000) := imul_nn (52004349/1000000000) (157920287/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-141541611/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (61986593/400000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4616747197/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (854720393/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp131 rp132 h1 h2
  have hx20r : (84518594633752171437/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (1057493492564875111/25600000000000000) := imul_nn (84518594633752171437/2048000000000000000) (1057493492564875111/25600000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1871433/524288) (1892279/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (7351/2048) (10423/524288) (by norm_num) hx20
  have hc20r : (-4550125599/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8926326411/10000000000) := cos_encl2 _ (7351/2048) (isub (-4550125599/5000000000) (-8926326411/10000000000) (imul_py (-1802835893/2000000000) (-140818721/156250000) pt130.1 hd20.1 (by norm_num)) (imul_nx (-86071733/10000000000) (86071733/10000000000) pt130.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4508704353/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2074719847/5000000000) := sin_encl2 _ (7351/2048) (iadd (-4508704353/10000000000) (-2074719847/5000000000) (imul_py (-4329499807/10000000000) (-54108053/125000000) pt130.2 hd20.1 (by norm_num)) (imul_nx (-89602273/5000000000) (89602273/5000000000) pt130.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4550125599/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-8926326411/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4508704353/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2074719847/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-2034879361/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-59522187/312500000) := imul_px (-2034879361/10000000000) (-59522187/312500000) hp20 hc20 (by norm_num)
  have hi20 : (-1008177603/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-885412301/10000000000) := imul_px (-1008177603/10000000000) (-885412301/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-342823427/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-355045159/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1804284797/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (5952350843/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp134 rp135 h1 h2
  have hx21r : (85895111535464356453/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (6716977628229281/160000000000000) := imul_nn (85895111535464356453/2048000000000000000) (6716977628229281/160000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4447463/1048576) (4490009/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (1091/256) (21273/1048576) (by norm_num) hx21
  have hc21r : (-4538308579/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4172173923/10000000000) := cos_encl2 _ (1091/256) (isub (-4538308579/10000000000) (-4172173923/10000000000) (imul_py (-2177844717/5000000000) (-1088698267/2500000000) pt133.1 hd21.1 (by norm_num)) (imul_nx (-36523829/2000000000) (36523829/2000000000) pt133.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9089919841/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356453407/400000000) := sin_encl2 _ (1091/256) (iadd (-9089919841/10000000000) (-356453407/400000000) (imul_py (-9001553731/10000000000) (-1799940257/2000000000) pt133.2 hd21.1 (by norm_num)) (imul_nx (-8836611/1000000000) (8836611/1000000000) pt133.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-4538308579/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4172173923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9089919841/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-356453407/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-61896297/625000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-868145923/10000000000) := imul_px (-61896297/625000000) (-868145923/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-495896097/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1854270567/10000000000) := imul_px (-495896097/2500000000) (-1854270567/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-466616021/1250000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-611595541/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (812492603/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1024520069/2500000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (29624159/500000000) (466616021/2500000000) hM hS21 (by norm_num)
  have e2 := imul_nn (11192799711/5000000000) (220737051/39062500) hT hI21 (by norm_num)
  have e3 := icmul (-1299822237/625000000) (-18231064383/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (218092681/1000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (40144084757/10000000000) := iadd (218092681/1000000000) (40144084757/10000000000) (iadd (11489041301/5000000000) (2918757457/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-51473579817/10000000000) (-131644783/78125000) hT hS21 (by norm_num)
  have f2 := imul_py (-1024520069/5000000000) (-787102209/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-10413818037/2500000000) (-38939681907/10000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (-11746795701/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (13426890031/5000000000) := isub (-11746795701/10000000000) (13426890031/5000000000) (isub (-6335809701/1250000000) (-7400746043/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (420508181/10000000000) (61896297/1250000000) hM hr21 (by norm_num)
  have u2 := imul_px (-27351769101/10000000000) (-2554420679/1000000000) hT hi21 (by norm_num)
  have hY := iadd (-673281523/250000000) (-12524518207/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6827935263/5000000000) (-2989868277/2500000000) hT hr21 (by norm_num)
  have v2 := imul_nx (179632461/2000000000) (495896097/5000000000) hM hi21 (by norm_num)
  have hYI := isub (-22886973/15625000) (-12857635413/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-33/128) (-31/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-190396057129/1000000000) (-475042567849/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (269317627/625000000) hT h2s (by norm_num)
  have g1 := imul_nx (164962507411/10000000000) (37711394879/2000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-170948557/2000000000) (0) hwi hi21 (by norm_num)
  have hZ := iadd (82053882313/5000000000) (37711394879/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-85349191/2000000000) (0) hwi hr21 (by norm_num)
  have g4 := imul_nx (352342980653/10000000000) (188833323229/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-378093392413/10000000000) (-352342980653/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3071333261/2000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (54357957179/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-34091743/50000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (32779424991/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3071333261/2000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 21 σ t (1/2) (33/64) (1765/128) (3661091/16777216) (3071333261/2000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (14093/1024) ≤ t) (h4 : t ≤ (28213/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14093/1024) ≤ t ∧ t ≤ (28213/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4884261607809092151/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9777880702581404821/1024000000000000000) := imul_nn (4884261607809092151/512000000000000000) (9777880702581404821/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1707059/524288) (1712077/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3339/1024) (2509/524288) (by norm_num) hx2
  have hc2r : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4961649359/5000000000) := cos_encl2 _ (3339/1024) (isub (-1986957869/2000000000) (-4961649359/5000000000) (imul_py (-124113761/125000000) (-9928987183/10000000000) pt59.1 hd2.1 (by norm_num)) (imul_nx (-1137693/2000000000) (1137693/2000000000) pt59.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1141148441/10000000000) := sin_encl2 _ (3339/1024) (iadd (-309048557/2500000000) (-1141148441/10000000000) (imul_py (-1188678141/10000000000) (-74291533/625000000) pt59.2 hd2.1 (by norm_num)) (imul_nx (-47516087/10000000000) (47516087/10000000000) pt59.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4961649359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1141148441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3474642953/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1373294819/2000000000) := imul_px (-3474642953/5000000000) (-1373294819/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-432352757/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-789623131/10000000000) := imul_px (-432352757/5000000000) (-789623131/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1525357047/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (626705181/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-432352757/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-789623131/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7741371492093269777/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30995148500218468787/2048000000000000000) := imul_nn (7741371492093269777/512000000000000000) (30995148500218468787/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2677131/1048576) (2692725/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1311/512) (7797/1048576) (by norm_num) hx3
  have hc3r : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4158922371/5000000000) := cos_encl2 _ (1311/512) (isub (-839970579/1000000000) (-4158922371/5000000000) (imul_py (-835889081/1000000000) (-4179329861/5000000000) pt62.1 hd3.1 (by norm_num)) (imul_px (-2040749/500000000) (2040749/500000000) pt62.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2775569473/5000000000) := sin_encl2 _ (1311/512) (iadd (5426677141/10000000000) (2775569473/5000000000) (imul_nn (548883217/1000000000) (5488983917/10000000000) pt62.2 hd3.1 (by norm_num)) (imul_nx (-62155029/10000000000) (62155029/10000000000) pt62.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4158922371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2775569473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2383518633/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1160058911/2500000000) := imul_px (-2383518633/5000000000) (-1160058911/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1513677009/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1575203161/5000000000) := imul_nn (1513677009/5000000000) (1575203161/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-429080793/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1506709739/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (270331063/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2360783191/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9768523215624737547/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1955576140515028307/102400000000000000) := imul_nn (9768523215624737547/512000000000000000) (1955576140515028307/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (240741/1048576) (259995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (489/2048) (9627/1048576) (by norm_num) hx4
  have hc4r : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2434502759/2500000000) := cos_encl2 _ (489/2048) (isub (9694173967/10000000000) (2434502759/2500000000) (imul_nn (9715887751/10000000000) (2429074313/2500000000) pt65.1 hd4.1 (by norm_num)) (imul_px (-2714223/1250000000) (2714223/1250000000) pt65.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (613569501/2500000000) := sin_encl2 _ (489/2048) (iadd (2275767233/10000000000) (613569501/2500000000) (imul_nn (2364972779/10000000000) (1182536229/5000000000) pt65.2 hd4.1 (by norm_num)) (imul_px (-44602773/5000000000) (44602773/5000000000) pt65.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2434502759/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (613569501/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (145049529/312500000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4764674263/10000000000) := imul_nn (145049529/312500000) (4764674263/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1089640739/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (7505277/62500000) := imul_nn (1089640739/10000000000) (7505277/62500000) hp4 hs4 (by norm_num)
  have hS4 : (731315439/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (814491131/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3252289243/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3561627511/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22681808499920622531/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4540707182352837287/204800000000000000) := imul_nn (22681808499920622531/1024000000000000000) (4540707182352837287/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3460511/1048576) (3483233/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6781/2048) (11361/1048576) (by norm_num) hx5
  have hc5r : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9837939921/10000000000) := cos_encl2 _ (6781/2048) (isub (-493753009/500000000) (-9837939921/10000000000) (imul_py (-394271573/400000000) (-1232026347/1250000000) pt68.1 hd5.1 (by norm_num)) (imul_nx (-3654171/2000000000) (3654171/2000000000) pt68.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1579434343/10000000000) := sin_encl2 _ (6781/2048) (iadd (-448280979/2500000000) (-1579434343/10000000000) (imul_py (-84316431/500000000) (-1686229639/10000000000) pt68.2 hd5.1 (by norm_num)) (imul_nx (-3337353/312500000) (3337353/312500000) pt68.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9837939921/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1579434343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-861317947/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-522981337/1250000000) := imul_px (-861317947/2000000000) (-522981337/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-781995139/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-671697279/10000000000) := imul_px (-781995139/10000000000) (-671697279/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1381327979/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-231471543/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (308786763/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (361241279/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25251266199817816253/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10110181981071245057/409600000000000000) := imul_nn (25251266199817816253/1024000000000000000) (10110181981071245057/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3046051/524288) (3058525/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11923/2048) (6237/524288) (by norm_num) hx6
  have hc6r : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9007228159/10000000000) := cos_encl2 _ (11923/2048) (isub (8900669183/10000000000) (9007228159/10000000000) (imul_nn (8953631873/10000000000) (8954265469/10000000000) pt71.1 hd6.1 (by norm_num)) (imul_nx (-5296269/1000000000) (5296269/1000000000) pt71.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4345256593/10000000000) := sin_encl2 _ (11923/2048) (iadd (-2279306947/5000000000) (-4345256593/10000000000) (imul_py (-4452092757/10000000000) (-445177773/1000000000) pt71.2 hd6.1 (by norm_num)) (imul_px (-106521137/10000000000) (106521137/10000000000) pt71.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9007228159/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4345256593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1717907039/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (223479207/625000000) := imul_nn (1717907039/5000000000) (223479207/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-1809667347/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-419336273/2500000000) := imul_px (-1809667347/10000000000) (-419336273/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2054486099/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (132489057/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (660626757/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (60629257/500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27423711730623363247/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13724990758830670863/512000000000000000) := imul_nn (27423711730623363247/1024000000000000000) (13724990758830670863/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (54009/32768) (54855/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1701/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-386749263/5000000000) := cos_encl2 _ (1701/1024) (isub (-515349833/5000000000) (-386749263/5000000000) (imul_py (-22553417/250000000) (-112757689/1250000000) pt74.1 hd7.1 (by norm_num)) (imul_px (-64281493/5000000000) (64281493/5000000000) pt74.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9970869963/10000000000) := sin_encl2 _ (1701/1024) (iadd (4973374453/5000000000) (9970869963/10000000000) (imul_nn (9958394531/10000000000) (4979612169/5000000000) pt74.2 hd7.1 (by norm_num)) (imul_nx (-18633/16000000) (18633/16000000) pt74.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-386749263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9970869963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-377901533/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-275106559/10000000000) := imul_px (-377901533/10000000000) (-275106559/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (35377131/100000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3655775941/10000000000) := imul_nn (35377131/100000000) (3655775941/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (838292283/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2374674581/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4198339857/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4868361081/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29305569646880751793/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58667284215438350851/2048000000000000000) := imul_nn (29305569646880751793/1024000000000000000) (58667284215438350851/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1827471/524288) (1842033/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7167/2048) (7281/524288) (by norm_num) hx8
  have hc8r : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9316724191/10000000000) := cos_encl2 _ (7167/2048) (isub (-9414929749/10000000000) (-9316724191/10000000000) (imul_py (-4683139283/5000000000) (-4682687687/5000000000) pt77.1 hd8.1 (by norm_num)) (imul_nx (-48651183/10000000000) (48651183/10000000000) pt77.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-843212047/2500000000) := sin_encl2 _ (7167/2048) (iadd (-29066661/80000000) (-843212047/2500000000) (imul_py (-3503259317/10000000000) (-437865187/1250000000) pt77.2 hd8.1 (by norm_num)) (imul_nx (-32518327/2500000000) (32518327/2500000000) pt77.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9316724191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-843212047/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-402783363/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1543357383/5000000000) := imul_px (-402783363/1250000000) (-1543357383/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1243510869/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1117455029/10000000000) := imul_px (-1243510869/10000000000) (-1117455029/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-772841169/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-142408037/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (738707247/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (937726513/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7741371492096539353/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61990297000411912643/2048000000000000000) := imul_nn (7741371492096539353/256000000000000000) (61990297000411912643/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5355065/1048576) (5385671/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10489/2048) (15303/1048576) (by norm_num) hx9
  have hc9r : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2056291757/5000000000) := cos_encl2 _ (10489/2048) (isub (76887507/200000000) (2056291757/5000000000) (imul_nn (3978267579/10000000000) (795738257/2000000000) pt80.1 hd9.1 (by norm_num)) (imul_nx (-133892229/10000000000) (133892229/10000000000) pt80.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9115379467/10000000000) := sin_encl2 _ (10489/2048) (iadd (-9232487149/10000000000) (-9115379467/10000000000) (imul_py (-9174421817/10000000000) (-9173444799/10000000000) pt80.2 hd9.1 (by norm_num)) (imul_px (-14516333/2500000000) (14516333/2500000000) pt80.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2056291757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9115379467/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (598210741/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1324596653/10000000000) := imul_nn (598210741/5000000000) (1324596653/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-297363483/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2836829087/10000000000) := imul_px (-297363483/1000000000) (-2836829087/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-43657607/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (153139117/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9402921/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (182815393/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3245033171555189923/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32481416614333092897/1024000000000000000) := imul_nn (3245033171555189923/102400000000000000) (32481416614333092897/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (287149/1048576) (319059/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (37/128) (15955/1048576) (by norm_num) hx10
  have hc10r : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925697753/2000000000) := cos_encl2 _ (37/128) (isub (9540632339/10000000000) (1925697753/2000000000) (imul_nn (4792002879/5000000000) (4792557673/5000000000) pt83.1 hd10.1 (by norm_num)) (imul_px (-43373419/10000000000) (43373419/10000000000) pt83.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (599276673/2000000000) := sin_encl2 _ (37/128) (iadd (2704361571/10000000000) (599276673/2000000000) (imul_nn (712551869/2500000000) (142526873/500000000) pt83.2 hd10.1 (by norm_num)) (imul_px (-29169181/2000000000) (29169181/2000000000) pt83.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925697753/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (599276673/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (280754613/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (183574923/625000000) := imul_nn (280754613/1000000000) (183574923/625000000) hp10 hc10 (by norm_num)
  have hi10 : (795819353/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (114256943/1250000000) := imul_nn (795819353/10000000000) (114256943/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1229142637/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (887438809/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (777013511/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1828132509/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16896769039767118681/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67651819331485607019/2048000000000000000) := imul_nn (16896769039767118681/512000000000000000) (67651819331485607019/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (12989/8192) (13251/8192) hx11r (by norm_num)
  have hd11 := dtrig _ (205/128) (131/8192) (by norm_num) hx11
  have hc11r : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18467179/1250000000) := cos_encl2 _ (205/128) (isub (-467449631/10000000000) (-18467179/1250000000) (imul_py (-153806599/5000000000) (-61514773/2000000000) pt86.1 hd11.1 (by norm_num)) (imul_px (-159836433/10000000000) (159836433/10000000000) pt86.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000037339/2000000000) := sin_encl2 _ (205/128) (iadd (1248633811/1250000000) (2000037339/2000000000) (imul_nn (2498497399/2500000000) (9995267587/10000000000) pt86.2 hd11.1 (by norm_num)) (imul_nx (-1229777/2500000000) (1229777/2500000000) pt86.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-18467179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000037339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-33939619/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-645759/156250000) := imul_px (-33939619/2500000000) (-645759/156250000) hp11 hc11 (by norm_num)
  have hi11 : (279437687/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (290429173/1000000000) := imul_nn (279437687/1000000000) (290429173/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (1161263399/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (175421333/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3571390381/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4732424239/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35019789415449078859/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70106671310494038209/2048000000000000000) := imul_nn (35019789415449078859/1024000000000000000) (70106671310494038209/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (729489/262144) (738159/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5733/2048) (4335/262144) (by norm_num) hx12
  have hc12r : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4681570359/5000000000) := cos_encl2 _ (5733/2048) (isub (-592214611/625000000) (-4681570359/5000000000) (imul_py (-588745703/625000000) (-4709321623/5000000000) pt89.1 hd12.1 (by norm_num)) (imul_px (-867227/156250000) (867227/156250000) pt89.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3512096389/10000000000) := sin_encl2 _ (5733/2048) (iadd (3200088079/10000000000) (3512096389/10000000000) (imul_nn (419482847/1250000000) (839080423/2500000000) pt89.2 hd12.1 (by norm_num)) (imul_nx (-155774697/10000000000) (155774697/10000000000) pt89.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4681570359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3512096389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2631155203/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2500957171/10000000000) := imul_px (-2631155203/10000000000) (-2500957171/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (854764813/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (195049027/2000000000) := imul_nn (854764813/10000000000) (195049027/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-61725681/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1007469489/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2213077597/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2853834687/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36147831294692221707/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7236491622208753759/204800000000000000) := imul_nn (36147831294692221707/1024000000000000000) (7236491622208753759/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2036451/524288) (2054429/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (3995/1024) (8989/524288) (by norm_num) hx13
  have hc13r : (-921000231/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7130758987/10000000000) := cos_encl2 _ (3995/1024) (isub (-921000231/1250000000) (-7130758987/10000000000) (imul_py (-906239151/1250000000) (-7248847627/10000000000) pt92.1 hd13.1 (by norm_num)) (imul_nx (-369027/31250000) (369027/31250000) pt92.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7011880917/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6762266791/10000000000) := sin_encl2 _ (3995/1024) (iadd (-7011880917/10000000000) (-6762266791/10000000000) (imul_py (-6887580017/10000000000) (-6886567691/10000000000) pt92.2 hd13.1 (by norm_num)) (imul_nx (-1243009/100000000) (1243009/100000000) pt92.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-921000231/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7130758987/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7011880917/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6762266791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-98161891/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1825379393/10000000000) := imul_px (-98161891/500000000) (-1825379393/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1868347767/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-216381287/1250000000) := imul_px (-1868347767/10000000000) (-216381287/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-90874649/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-51119369/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2557807427/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1988309539/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (464902936828182647/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9306965555057562047/256000000000000000) := imul_nn (464902936828182647/12800000000000000) (9306965555057562047/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (642821/131072) (647419/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (315/64) (2299/131072) (by norm_num) hx14
  have hc14r : (1907686767/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (450227403/2000000000) := cos_encl2 _ (315/64) (isub (1907686767/10000000000) (450227403/2000000000) (imul_nn (415850389/2000000000) (2079571837/10000000000) pt95.1 hd14.1 (by norm_num)) (imul_nx (-85782589/5000000000) (85782589/5000000000) pt95.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-306807967/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2435849757/2500000000) := sin_encl2 _ (315/64) (iadd (-306807967/312500000) (-2435849757/2500000000) (imul_py (-9781379299/10000000000) (-9779874673/10000000000) pt95.2 hd14.1 (by norm_num)) (imul_px (-7295129/2000000000) (7295129/2000000000) pt95.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1907686767/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (450227403/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-306807967/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2435849757/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (117372479/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (577337761/10000000000) := imul_nn (117372479/2500000000) (577337761/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1258967879/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2397892397/10000000000) := imul_px (-1258967879/5000000000) (-2397892397/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1802376309/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-240572143/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (39871669/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1578726681/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (38164551484120212203/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (298446173139538567/8000000000000000) := imul_nn (38164551484120212203/1024000000000000000) (298446173139538567/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3069255/524288) (3088057/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6013/1024) (9401/524288) (by norm_num) hx15
  have hc15r : (4546813257/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2309603987/2500000000) := cos_encl2 _ (6013/1024) (isub (4546813257/5000000000) (2309603987/2500000000) (imul_nn (4582642203/5000000000) (1145844757/1250000000) pt98.1 hd15.1 (by norm_num)) (imul_nx (-17914473/2500000000) (17914473/2500000000) pt98.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2080342823/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1915652601/5000000000) := sin_encl2 _ (6013/1024) (iadd (-2080342823/5000000000) (-1915652601/5000000000) (imul_py (-3996316649/10000000000) (-3995674199/10000000000) pt98.2 hd15.1 (by norm_num)) (imul_px (-164368997/10000000000) (164368997/10000000000) pt98.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4546813257/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2309603987/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2080342823/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1915652601/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (215743823/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2286523939/10000000000) := imul_nn (215743823/1000000000) (2286523939/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-10297769/100000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-908966769/10000000000) := imul_px (-10297769/100000000) (-908966769/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (355061921/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (511487949/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-989905231/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (83719989/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp57 rp58 h1 h2
  have hx16r : (19537046431256000153/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19555761405144047997/512000000000000000) := imul_nn (19537046431256000153/512000000000000000) (19555761405144047997/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (240741/524288) (259995/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (489/1024) (9627/524288) (by norm_num) hx16
  have hc16r : (8795398193/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8965677487/10000000000) := cos_encl2 _ (489/1024) (isub (8795398193/10000000000) (8965677487/10000000000) (imul_nn (355191569/400000000) (1776257291/2000000000) pt101.1 hd16.1 (by norm_num)) (imul_px (-10548879/1250000000) (10548879/1250000000) pt101.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2216048011/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4759027989/10000000000) := sin_encl2 _ (489/1024) (iadd (2216048011/5000000000) (4759027989/10000000000) (imul_nn (4595174607/10000000000) (1148987351/2500000000) pt101.2 hd16.1 (by norm_num)) (imul_px (-32615717/2000000000) (32615717/2000000000) pt101.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (8795398193/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8965677487/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2216048011/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4759027989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (126022031/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2146392003/10000000000) := imul_nn (126022031/625000000) (2146392003/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (254015443/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1139315979/10000000000) := imul_nn (254015443/2500000000) (1139315979/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2371414417/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4192343799/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (26156541/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1809075891/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp136 rp137 h1 h2
  have hx17r : (9982118914442751167/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (79933448075883272643/2048000000000000000) := imul_nn (9982118914442751167/256000000000000000) (79933448075883272643/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (677969/524288) (697775/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (2687/2048) (9903/524288) (by norm_num) hx17
  have hc17r : (1188003247/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (548330679/2000000000) := cos_encl2 _ (2687/2048) (isub (1188003247/5000000000) (548330679/2000000000) (imul_nn (639650423/2500000000) (2559058197/10000000000) pt104.1 hd17.1 (by norm_num)) (imul_px (-91297599/5000000000) (91297599/5000000000) pt104.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9616956003/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9715353883/10000000000) := sin_encl2 _ (2687/2048) (iadd (9616956003/10000000000) (9715353883/10000000000) (imul_nn (4832646353/5000000000) (483350859/500000000) pt104.2 hd17.1 (by norm_num)) (imul_px (-48336703/10000000000) (48336703/10000000000) pt104.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1188003247/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (548330679/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9616956003/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9715353883/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (527437901/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (636154429/10000000000) := imul_nn (527437901/10000000000) (636154429/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2134820383/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (450856801/2000000000) := imul_nn (2134820383/10000000000) (450856801/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (1449426159/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1207124557/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (540244231/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (507919987/1250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-233880383/1000000000) (-42463657/312500000) hM hS17 (by norm_num)
  have e2 := imul_nn (14870433491/5000000000) (1399408847/250000000) hT hI17 (by norm_num)
  have e3 := icmul (8966444317/10000000000) (10814625293/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (36368507469/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (65432142149/10000000000) := iadd (36368507469/10000000000) (65432142149/10000000000) (iadd (1712628947/625000000) (6827189607/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4987002651/1250000000) (8314600861/1250000000) hT hS17 (by norm_num)
  have f2 := imul_py (-39363799/200000000) (-1012957933/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (36291946511/10000000000) (7664565617/2000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (161634441/625000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (32193050327/10000000000) := isub (161634441/625000000) (32193050327/10000000000) (isub (40908979141/10000000000) (34242498419/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-154068651/5000000000) (-61809129/2500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (14690441239/5000000000) (15527371737/5000000000) hT hi17 (by norm_num)
  have hY := iadd (3634093147/1250000000) (15403753479/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (7258967127/10000000000) (438179319/500000000) hT hr17 (by norm_num)
  have v2 := imul_py (-218383763/2000000000) (-500348527/5000000000) hM hi17 (by norm_num)
  have hYI := isub (8259664181/10000000000) (1971101039/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-380064327717/2000000000) (-948267407417/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (860168457/2000000000) (8609924317/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-30222450673/2500000000) (-10003043419/1000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (918152577/10000000000) (485230367/2500000000) hwi hi17 (by norm_num)
  have hZ := iadd (-23994330023/2000000000) (-49044756361/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (113421361/5000000000) (547724149/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-214193233711/5000000000) (-404876117977/10000000000) hw hi17 (by norm_num)
  have hZI := isub (405102960699/10000000000) (428934191571/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4075331533/2000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (50414938617/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-88950679/2500000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (3770729603/1250000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4075331533/2000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 17 σ t (33/64) (17/32) (28213/2048) (1946435/8388608) (4075331533/2000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (28213/2048) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28213/2048) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9777880702555730991/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (9777880702555730991/1024000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (427999/131072) (429217/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6697/2048) (609/131072) (by norm_num) hx2
  have hc2r : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911588207/10000000000) := cos_encl2 _ (6697/2048) (isub (-4961798341/5000000000) (-9911588207/10000000000) (imul_py (-9917645971/10000000000) (-4958769459/5000000000) pt110.1 hd2.1 (by norm_num)) (imul_nx (-5950711/10000000000) (5950711/10000000000) pt110.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1234647149/10000000000) := sin_encl2 _ (6697/2048) (iadd (-1326821719/10000000000) (-1234647149/10000000000) (imul_py (-1280741347/10000000000) (-1280727521/10000000000) pt110.2 hd2.1 (by norm_num)) (imul_nx (-11520093/2500000000) (11520093/2500000000) pt110.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9911588207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1234647149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-27765827/40000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6858370951/10000000000) := imul_px (-27765827/40000000) (-6858370951/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-928098539/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-85432001/1000000000) := imul_px (-928098539/10000000000) (-85432001/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (12234173/40000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3141629049/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-928098539/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-85432001/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15497574250083546457/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (15497574250083546457/1024000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (336583/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2637/1024) (953/131072) (by norm_num) hx3
  have hc3r : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4199579137/5000000000) := cos_encl2 _ (2637/1024) (isub (-847741103/1000000000) (-4199579137/5000000000) (imul_py (-527399761/625000000) (-1054771641/1250000000) pt111.1 hd3.1 (by norm_num)) (imul_px (-19507427/5000000000) (19507427/5000000000) pt111.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2713654357/5000000000) := sin_encl2 _ (2637/1024) (iadd (1326114719/2500000000) (2713654357/5000000000) (imul_nn (5365812877/10000000000) (5365954713/10000000000) pt111.2 hd3.1 (by norm_num)) (imul_nx (-61354001/10000000000) (61354001/10000000000) pt111.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4199579137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2713654357/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4811136879/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-468559763/1000000000) := imul_px (-4811136879/10000000000) (-468559763/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (739793177/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (616025931/2000000000) := imul_nn (739793177/2500000000) (616025931/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1752593629/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1543968581/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2031074169/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (445161929/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19555761405124581027/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (19555761405124581027/1024000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (64887/262144) (69769/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (263/1024) (2441/262144) (by norm_num) hx4
  have hc4r : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (605977453/625000000) := cos_encl2 _ (263/1024) (isub (9647912603/10000000000) (605977453/625000000) (imul_nn (9671566267/10000000000) (604499099/625000000) pt112.1 hd4.1 (by norm_num)) (imul_px (-739177/312500000) (739177/312500000) pt112.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (657569479/2500000000) := sin_encl2 _ (263/1024) (iadd (2450042993/10000000000) (657569479/2500000000) (imul_nn (254010539/1000000000) (2540215519/10000000000) pt112.2 hd4.1 (by norm_num)) (imul_px (-90062397/10000000000) (90062397/10000000000) pt112.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (605977453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (657569479/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2309717459/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4743942333/10000000000) := imul_nn (2309717459/5000000000) (4743942333/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (146635529/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (643479323/5000000000) := imul_nn (146635529/1250000000) (643479323/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2866841289/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (399996719/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3204158401/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3512768291/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45407071823476940571/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (45407071823476940571/2048000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1741613/524288) (1752787/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6825/2048) (5587/524288) (by norm_num) hx5
  have hc5r : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898753853/5000000000) := cos_encl2 _ (6825/2048) (isub (-4919255053/5000000000) (-4898753853/5000000000) (imul_py (-9818287643/10000000000) (-9817730169/10000000000) pt113.1 hd5.1 (by norm_num)) (imul_nx (-20222463/10000000000) (20222463/10000000000) pt113.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1792955189/10000000000) := sin_encl2 _ (6825/2048) (iadd (-2002317293/10000000000) (-1792955189/10000000000) (imul_py (-474422529/2500000000) (-948791183/5000000000) pt113.2 hd5.1 (by norm_num)) (imul_nx (-104627177/10000000000) (104627177/10000000000) pt113.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4898753853/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1792955189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2145324983/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-20833279/50000000) := imul_px (-2145324983/5000000000) (-20833279/50000000) hp5 hc5 (by norm_num)
  have hi5 : (-43661299/500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-95312851/1250000000) := imul_px (-43661299/500000000) (-95312851/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-1423808677/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-15104407/156250000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2330932421/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2750265483/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50550909905304764773/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (50550909905304764773/2048000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (382291/65536) (383853/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (11971/2048) (781/65536) (by norm_num) hx6
  have hc6r : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1821336671/2000000000) := cos_encl2 _ (11971/2048) (isub (225123969/250000000) (1821336671/2000000000) (imul_nn (2263874881/2500000000) (9056142591/10000000000) pt114.1 hd6.1 (by norm_num)) (imul_nx (-12635191/2500000000) (12635191/2500000000) pt114.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1033199847/2500000000) := sin_encl2 _ (11971/2048) (iadd (-543618339/1250000000) (-1033199847/2500000000) (imul_py (-2120511813/5000000000) (-2120361237/5000000000) pt114.2 hd6.1 (by norm_num)) (imul_px (-53961543/5000000000) (53961543/5000000000) pt114.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1821336671/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1033199847/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2715681/7812500) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3615148791/10000000000) := imul_nn (2715681/7812500) (3615148791/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-215804273/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1595332893/10000000000) := imul_px (-215804273/1250000000) (-1595332893/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2052263003/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2648466743/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (604498237/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (115493259/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (54899963035271194727/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (54899963035271194727/2048000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (877399/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1727/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1025286017/10000000000) := cos_encl2 _ (1727/1024) (isub (-256799093/2000000000) (-1025286017/10000000000) (imul_py (-57734483/500000000) (-577295911/5000000000) pt115.1 hd7.1 (by norm_num)) (imul_px (-25861161/2000000000) (25861161/2000000000) pt115.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9948142233/10000000000) := sin_encl2 _ (1727/1024) (iadd (99172379/100000000) (9948142233/10000000000) (imul_nn (9932269251/10000000000) (4966555441/5000000000) pt115.2 hd7.1 (by norm_num)) (imul_nx (-15031351/10000000000) (15031351/10000000000) pt115.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1025286017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9948142233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-117692833/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-5697791/156250000) := imul_px (-117692833/2500000000) (-5697791/156250000) hp7 hc7 (by norm_num)
  have hi7 : (176360853/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1823721459/5000000000) := imul_nn (176360853/500000000) (1823721459/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1581491671/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2283808119/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4131715297/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1200593877/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58667284215386833913/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (58667284215386833913/2048000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3684057/1048576) (3713319/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (903/256) (14631/1048576) (by norm_num) hx8
  have hc8r : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9211759307/10000000000) := cos_encl2 _ (903/256) (isub (-9317660569/10000000000) (-9211759307/10000000000) (imul_py (-4632580451/5000000000) (-4632129487/5000000000) pt116.1 hd8.1 (by norm_num)) (imul_nx (-52499667/10000000000) (52499667/10000000000) pt116.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3632906461/10000000000) := sin_encl2 _ (903/256) (iadd (-486478773/1250000000) (-3632906461/10000000000) (imul_py (-1881275729/5000000000) (-3762185187/10000000000) pt116.2 hd8.1 (by norm_num)) (imul_nx (-64639363/5000000000) (64639363/5000000000) pt116.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9211759307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3632906461/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-797244113/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3051938953/10000000000) := imul_px (-797244113/2500000000) (-3051938953/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-41624433/312500000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1203614681/10000000000) := imul_px (-41624433/312500000) (-1203614681/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1607484781/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-384065417/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2799733441/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3598760827/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15497574250090091873/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (15497574250090091873/512000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5385329/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2637/512) (15247/1048576) (by norm_num) hx9
  have hc9r : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1093246621/2500000000) := cos_encl2 _ (2637/512) (isub (64205893/156250000) (1093246621/2500000000) (imul_nn (4240857631/10000000000) (848261201/2000000000) pt117.1 hd9.1 (by norm_num)) (imul_nx (-131680479/10000000000) (131680479/10000000000) pt117.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4496690771/5000000000) := sin_encl2 _ (2637/512) (iadd (-9117681787/10000000000) (-4496690771/5000000000) (imul_py (-4528005173/5000000000) (-9055052983/10000000000) pt117.2 hd9.1 (by norm_num)) (imul_px (-61671441/10000000000) (61671441/10000000000) pt117.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1093246621/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4496690771/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (79926961/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1408468239/10000000000) := imul_nn (79926961/625000000) (1408468239/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2936657879/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1399430843/5000000000) := imul_px (-2936657879/10000000000) (-1399430843/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-65730681/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (128067481/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-68462219/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (799899141/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6496283322861461243/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (6496283322861461243/204800000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159437/524288) (175411/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (327/1024) (7987/524288) (by norm_num) hx10
  have hc10r : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9542266019/10000000000) := cos_encl2 _ (327/1024) (isub (2361378571/2500000000) (9542266019/10000000000) (imul_nn (296666853/312500000) (9494441007/10000000000) pt118.1 hd10.1 (by norm_num)) (imul_px (-11956253/2500000000) (11956253/2500000000) pt118.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65679993/200000000) := sin_encl2 _ (327/1024) (iadd (149717943/500000000) (65679993/200000000) (imul_nn (3138997113/10000000000) (3139361397/10000000000) pt118.2 hd10.1 (by norm_num)) (imul_px (-144638253/10000000000) (144638253/10000000000) pt118.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9542266019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (65679993/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1389777749/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1455448133/5000000000) := imul_nn (1389777749/5000000000) (1455448133/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (881157593/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (125224217/1250000000) := imul_nn (881157593/10000000000) (125224217/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2450902093/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3551233671/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (148846631/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1801692877/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33825909665717002721/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (846457031298139839/25600000000000000) := imul_nn (33825909665717002721/1024000000000000000) (846457031298139839/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1695355/1048576) (1728901/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (209/128) (16773/1048576) (by norm_num) hx11
  have hc11r : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92006541/2000000000) := cos_encl2 _ (209/128) (isub (-389708287/5000000000) (-92006541/2000000000) (imul_py (-123952857/2000000000) (-309842497/5000000000) pt119.1 hd11.1 (by norm_num)) (imul_px (-159652289/10000000000) (159652289/10000000000) pt119.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990689871/10000000000) := sin_encl2 _ (209/128) (iadd (4984792749/5000000000) (9990689871/10000000000) (imul_nn (1995899847/2000000000) (4990388067/5000000000) pt119.2 hd11.1 (by norm_num)) (imul_nx (-9913737/10000000000) (9913737/10000000000) pt119.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-92006541/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9990689871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-45272217/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-16086391/1250000000) := imul_px (-45272217/2000000000) (-16086391/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (348615759/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2901533627/10000000000) := imul_nn (348615759/1250000000) (2901533627/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (139033813/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3422542543/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3533159227/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (587903313/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70106671310442408419/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (877172047375479229/25600000000000000) := imul_nn (70106671310442408419/2048000000000000000) (877172047375479229/25600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (738053/262144) (746747/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (725/256) (4347/262144) (by norm_num) hx12
  have hc12r : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9472846169/10000000000) := cos_encl2 _ (725/256) (isub (-9575189807/10000000000) (-9472846169/10000000000) (imul_py (-238116819/250000000) (-595210201/625000000) pt120.1 hd12.1 (by norm_num)) (imul_px (-50517047/10000000000) (50517047/10000000000) pt120.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3204351953/10000000000) := sin_encl2 _ (725/256) (iadd (1444023769/5000000000) (3204351953/10000000000) (imul_nn (38074879/125000000) (3046409171/10000000000) pt120.2 hd12.1 (by norm_num)) (imul_nx (-78971391/5000000000) (78971391/5000000000) pt120.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9472846169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3204351953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1329427817/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2530260227/10000000000) := imul_px (-1329427817/5000000000) (-2530260227/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (771416709/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (222447529/2500000000) := imul_nn (771416709/10000000000) (222447529/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-217157313/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (223070579/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (67258999/156250000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (279650831/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72364916222035879587/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (90542712318423779/2560000000000000) := imul_nn (72364916222035879587/2048000000000000000) (90542712318423779/2560000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2054423/524288) (2072297/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2015/512) (8937/524288) (by norm_num) hx13
  have hc13r : (-1782967343/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1721932669/2500000000) := cos_encl2 _ (2015/512) (isub (-1782967343/2500000000) (-1721932669/2500000000) (imul_py (-7010309263/10000000000) (-1401858157/2000000000) pt121.1 hd13.1 (by norm_num)) (imul_nx (-121560109/10000000000) (121560109/10000000000) pt121.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3625403137/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7010775107/10000000000) := sin_encl2 _ (2015/512) (iadd (-3625403137/5000000000) (-7010775107/10000000000) (imul_py (-7131308719/10000000000) (-3565136331/5000000000) pt121.2 hd13.1 (by norm_num)) (imul_nx (-23899511/2000000000) (23899511/2000000000) pt121.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1782967343/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1721932669/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3625403137/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7010775107/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-47507981/250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-88158369/500000000) := imul_px (-47507981/250000000) (-88158369/500000000) hp13 hc13 (by norm_num)
  have hi13 : (-966005261/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1794665117/10000000000) := imul_px (-966005261/5000000000) (-1794665117/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1167316933/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-108860633/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1186282707/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3798351503/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (930696555505110127/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (116448404669312707/3200000000000000) := imul_nn (930696555505110127/25600000000000000) (116448404669312707/3200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1294835/262144) (1304077/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1269/256) (4621/262144) (by norm_num) hx14
  have hc14r : (2250687961/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (518624191/2000000000) := cos_encl2 _ (1269/256) (isub (2250687961/10000000000) (518624191/2000000000) (imul_nn (2421716299/10000000000) (2422092617/10000000000) pt122.1 hd14.1 (by norm_num)) (imul_nx (-85514169/5000000000) (85514169/5000000000) pt122.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-304529259/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1931607389/2000000000) := sin_encl2 _ (1269/256) (iadd (-304529259/312500000) (-1931607389/2000000000) (imul_py (-9702240327/10000000000) (-4850366453/5000000000) pt122.2 hd14.1 (by norm_num)) (imul_px (-42695961/10000000000) (42695961/10000000000) pt122.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2250687961/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (518624191/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-304529259/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1931607389/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (110780797/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (332522329/5000000000) := imul_nn (110780797/2000000000) (332522329/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1249617339/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2376884421/10000000000) := imul_px (-1249617339/5000000000) (-2376884421/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1780729881/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-102920203/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-7916829/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (710733541/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76402220323670158723/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3734147347614827/100000000000000) := imul_nn (76402220323670158723/2048000000000000000) (3734147347614827/100000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3087973/524288) (3106715/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12099/2048) (9371/524288) (by norm_num) hx15
  have hc15r : (4618160503/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368896939/10000000000) := cos_encl2 _ (12099/2048) (isub (4618160503/5000000000) (9368896939/10000000000) (imul_nn (9301865933/10000000000) (2325838003/2500000000) pt123.1 hd15.1 (by norm_num)) (imul_nx (-65544927/10000000000) (65544927/10000000000) pt123.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3833388503/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-218764431/625000000) := sin_encl2 _ (12099/2048) (iadd (-3833388503/10000000000) (-218764431/625000000) (imul_py (-458387823/1250000000) (-733303363/2000000000) pt123.2 hd15.1 (by norm_num)) (imul_px (-166285919/10000000000) (166285919/10000000000) pt123.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4618160503/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9368896939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3833388503/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-218764431/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2191292111/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (231881821/1000000000) := imul_nn (2191292111/10000000000) (231881821/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-94877029/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-12975317/156250000) := imul_px (-94877029/1000000000) (-12975317/156250000) hp15 hs15 (by norm_num)
  have hS15 : (41056223/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (528244451/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-537719777/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (295523397/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp57 rp58 h1 h2
  have hx16r : (39111522810262224673/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (244680954737739657/6400000000000000) := imul_nn (39111522810262224673/1024000000000000000) (244680954737739657/6400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (519811/1048576) (558461/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1053/2048) (19325/1048576) (by norm_num) hx16
  have hc16r : (4307471869/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (274928091/312500000) := cos_encl2 _ (1053/2048) (isub (4307471869/5000000000) (274928091/312500000) (imul_nn (8705581973/10000000000) (8707060677/10000000000) pt124.1 hd16.1 (by norm_num)) (imul_px (-18127647/2000000000) (18127647/2000000000) pt124.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1189183357/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2539253331/5000000000) := sin_encl2 _ (1053/2048) (iadd (1189183357/2500000000) (2539253331/5000000000) (imul_nn (2458601217/5000000000) (614754707/1250000000) pt124.2 hd16.1 (by norm_num)) (imul_px (-80234503/5000000000) (80234503/5000000000) pt124.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4307471869/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (274928091/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1189183357/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2539253331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1974983159/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2106177767/10000000000) := imul_nn (1974983159/10000000000) (2106177767/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1090485173/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1215799487/10000000000) := imul_nn (1090485173/10000000000) (1215799487/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2385545389/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4219155571/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15045619/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1806846281/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp136 rp137 h1 h2
  have hx17r : (19983362018957875447/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1000124310452160183/25600000000000000) := imul_nn (19983362018957875447/512000000000000000) (1000124310452160183/25600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1395537/1048576) (1434799/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (691/512) (19631/1048576) (by norm_num) hx17
  have hc17r : (502709711/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (37133327/156250000) := cos_encl2 _ (691/512) (isub (502709711/2500000000) (37133327/156250000) (imul_nn (137093353/625000000) (548469531/2500000000) pt125.1 hd17.1 (by norm_num)) (imul_px (-45663701/2500000000) (45663701/2500000000) pt125.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4856797339/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1959490041/2000000000) := sin_encl2 _ (691/512) (iadd (4856797339/5000000000) (1959490041/2000000000) (imul_nn (1219333443/1250000000) (9756377339/10000000000) pt125.2 hd17.1 (by norm_num)) (imul_px (-20536433/5000000000) (20536433/5000000000) pt125.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (502709711/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (37133327/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4856797339/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1959490041/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (89275229/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (551434383/10000000000) := imul_nn (89275229/2000000000) (551434383/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2156272723/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (142083317/625000000) := imul_nn (2156272723/10000000000) (142083317/625000000) hp17 hs17 (by norm_num)
  have hS17 : (1415960767/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2385294977/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1085659171/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (4080179353/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp138 rp139 h1 h2
  have hx18r : (10193257300687244339/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (51015061526883109/1280000000000000) := imul_nn (10193257300687244339/256000000000000000) (51015061526883109/1280000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2220885/1048576) (2261163/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4377/2048) (20139/1048576) (by norm_num) hx18
  have hc18r : (-1105626867/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5203010923/10000000000) := cos_encl2 _ (4377/2048) (isub (-1105626867/2000000000) (-5203010923/10000000000) (imul_py (-2683033739/5000000000) (-268253889/500000000) pt126.1 hd18.1 (by norm_num)) (imul_px (-162066857/10000000000) (162066857/10000000000) pt126.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (833370719/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8541385413/10000000000) := sin_encl2 _ (4377/2048) (iadd (833370719/1000000000) (8541385413/10000000000) (imul_nn (1687353627/2000000000) (2109581117/2500000000) pt126.2 hd18.1 (by norm_num)) (imul_nx (-20612189/2000000000) (20612189/2000000000) pt126.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1105626867/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-5203010923/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (833370719/1000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (8541385413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-124545777/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-140055741/1250000000) := imul_px (-124545777/1000000000) (-140055741/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (1794627847/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (962163199/5000000000) := imul_nn (1794627847/10000000000) (962163199/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (396615941/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1825072013/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3965946189/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (6004505751/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp140 rp141 h1 h2
  have hx19r : (83071456919196223287/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (129923369955758701/3200000000000000) := imul_nn (83071456919196223287/2048000000000000000) (129923369955758701/3200000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3001757/1048576) (3042915/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (5903/2048) (20579/1048576) (by norm_num) hx19
  have hc19r : (-971609291/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1922720287/2000000000) := cos_encl2 _ (5903/2048) (isub (-971609291/1000000000) (-1922720287/2000000000) (imul_py (-9665777907/10000000000) (-4831958219/5000000000) pt127.1 hd19.1 (by norm_num)) (imul_px (-50315003/10000000000) (50315003/10000000000) pt127.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (1186772009/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (172089523/625000000) := sin_encl2 _ (5903/2048) (iadd (1186772009/5000000000) (172089523/625000000) (imul_nn (1281620663/5000000000) (128186753/500000000) pt127.2 hd19.1 (by norm_num)) (imul_nx (-47424327/2500000000) (47424327/2500000000) pt127.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-971609291/1000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1922720287/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (1186772009/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (172089523/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1064399419/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1005814613/5000000000) := imul_px (-1064399419/5000000000) (-1005814613/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (496659919/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (603277849/10000000000) := imul_nn (496659919/10000000000) (603277849/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-271167537/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (4096287/25000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1115651527/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (16519459/25000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-793655607/10000000000) (16418347/625000000) hM hS19 (by norm_num)
  have e2 := imul_nn (1229526427/200000000) (91115141047/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-20223588961/5000000000) (-19110477647/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (20235487821/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (10631375861/2000000000) := iadd (20235487821/10000000000) (10631375861/2000000000) (iadd (60682665743/10000000000) (91377834599/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-934786529/1250000000) (4518716597/2000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1600322591/5000000000) (-2091846613/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (9436538461/10000000000) (11462279131/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-67394899/40000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (8178844853/5000000000) := isub (-67394899/40000000) (8178844853/5000000000) (isub (-5386445619/10000000000) (25794228167/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (942951199/10000000000) (515568469/5000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (6841926901/10000000000) (1663727193/2000000000) hT hi19 (by norm_num)
  have hY := iadd (77848781/100000000) (9349772903/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7338535057/2500000000) (-27711960621/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-292212709/10000000000) (-232809337/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-29121330891/10000000000) (-3427468489/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-951977844239/5000000000) (-1900165388583/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2152481079/5000000000) (8618164063/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (38224282299/1000000000) (101328466431/2500000000) hw hr19 (by norm_num)
  have g2 := imul_nn (42762043/2000000000) (129978687/2500000000) hwi hi19 (by norm_num)
  have hZ := iadd (76491326641/2000000000) (50729222559/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-366926753/2000000000) (-865998769/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-57430714617/5000000000) (-47186799399/5000000000) hw hi19 (by norm_num)
  have hZI := isub (92538965033/10000000000) (22799086093/2000000000) g3 g4 (by norm_num)
  have hPR2 : (8619021371/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (51044412977/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-2732978141/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (31418335111/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8619021371/5000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 19 σ t (33/64) (17/32) (1765/128) (3675893/16777216) (8619021371/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (28159/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (28159/2048) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp142 rp143 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9759165728706262303/1024000000000000000) := imul_nn (2437452060435772731/256000000000000000) (9759165728706262303/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1697697/524288) (1702495/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6641/2048) (2399/524288) (by norm_num) hx2
  have hc2r : (-1244196489/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4972116461/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244196489/1250000000) (-4972116461/5000000000) (imul_py (-4974477247/5000000000) (-497442517/500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2308709/5000000000) (2308709/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1054634469/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-192715291/2000000000) := sin_encl2 _ (6641/2048) (iadd (-1054634469/10000000000) (-192715291/2000000000) (imul_py (-201822149/2000000000) (-1009100179/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11380931/2500000000) (11380931/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1244196489/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4972116461/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1054634469/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-192715291/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-860928093/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1361367579/2000000000) := imul_px (-860928093/1250000000) (-1361367579/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-729759689/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-659569097/10000000000) := imul_px (-729759689/10000000000) (-659569097/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (389071907/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (638632421/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-729759689/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-659569097/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp144 rp145 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30935823436630342841/2048000000000000000) := imul_nn (3863270113098131437/256000000000000000) (30935823436630342841/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323545/524288) (1331175/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5185/2048) (3815/524288) (by norm_num) hx3
  have hc3r : (-4119495281/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8155421113/10000000000) := cos_encl2 _ (5185/2048) (isub (-4119495281/5000000000) (-8155421113/10000000000) (imul_py (-4098657173/5000000000) (-8197097329/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-5209527/1250000000) (5209527/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (566768123/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5787128953/10000000000) := sin_encl2 _ (5185/2048) (iadd (566768123/1000000000) (5787128953/10000000000) (imul_nn (1431832319/2500000000) (5727480907/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-29824023/5000000000) (29824023/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4119495281/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8155421113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (566768123/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5787128953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2298124051/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4472193653/10000000000) := imul_px (-2298124051/5000000000) (-4472193653/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3107990093/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (645687849/2000000000) := imul_nn (3107990093/10000000000) (645687849/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-741836423/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-319757887/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (594557601/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (642217537/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp146 rp147 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1951833145740002201/102400000000000000) := imul_nn (4874904120874815807/256000000000000000) (1951833145740002201/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (12647/65536) (13849/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (207/1024) (601/65536) (by norm_num) hx4
  have hc4r : (1955510171/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907393483/5000000000) := cos_encl2 _ (207/1024) (isub (1955510171/2000000000) (4907393483/5000000000) (imul_nn (153061921/156250000) (9796374877/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18412089/10000000000) (18412089/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917822427/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2097582797/10000000000) := sin_encl2 _ (207/1024) (iadd (1917822427/10000000000) (2097582797/10000000000) (imul_nn (2007660399/10000000000) (80309793/400000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-22459493/2500000000) (22459493/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1955510171/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4907393483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917822427/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2097582797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4581190703/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2349668769/5000000000) := imul_nn (4581190703/10000000000) (2349668769/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (898579859/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (125540799/1250000000) := imul_nn (898579859/10000000000) (125540799/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (3097517857/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (342030599/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3276810263/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (178659827/500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp148 rp149 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4532016217625688341/204800000000000000) := imul_nn (11319176838142463511/512000000000000000) (4532016217625688341/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (106765/32768) (107475/32768) hx5r (by norm_num)
  have hd5 := dtrig _ (6695/2048) (355/32768) (by norm_num) hx5
  have hc5r : (-2483165563/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9904539589/10000000000) := cos_encl2 _ (6695/2048) (isub (-2483165563/2500000000) (-9904539589/10000000000) (imul_py (-4959445983/5000000000) (-79346479/80000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-6885143/5000000000) (6885143/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-344628559/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-232704449/2000000000) := sin_encl2 _ (6695/2048) (iadd (-344628559/2500000000) (-232704449/2000000000) (imul_py (-1271055537/10000000000) (-79436309/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-107458699/10000000000) (107458699/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2483165563/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9904539589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-344628559/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-232704449/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4224136897/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4107569321/10000000000) := imul_px (-4224136897/10000000000) (-4107569321/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-586250967/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-482531089/10000000000) := imul_px (-586250967/10000000000) (-482531089/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-7041369/62500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-687263331/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (42039989/156250000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3090665451/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp150 rp151 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10090830978803572451/409600000000000000) := imul_nn (12601444347074341993/512000000000000000) (10090830978803572451/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1510621/262144) (1516835/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5913/1024) (3107/262144) (by norm_num) hx6
  have hc6r : (4337545329/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8791169903/10000000000) := cos_encl2 _ (5913/1024) (isub (4337545329/5000000000) (8791169903/10000000000) (imul_nn (873282357/1000000000) (8733436991/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3608307/625000000) (3608307/625000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4974555897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4767191753/10000000000) := sin_encl2 _ (5913/1024) (iadd (-4974555897/10000000000) (-4767191753/10000000000) (imul_py (-1217761223/2500000000) (-2435351379/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-20702201/2000000000) (20702201/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4337545329/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8791169903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4974555897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4767191753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3256284719/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (169677403/500000000) := imul_nn (3256284719/10000000000) (169677403/500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1920267121/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-894707287/5000000000) := imul_px (-1920267121/10000000000) (-894707287/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2129665679/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2706284729/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (30811687/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1301250877/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp152 rp153 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13698720971818412109/512000000000000000) := imul_nn (13685586078299447507/512000000000000000) (13698720971818412109/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (209311/131072) (212705/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3297/2048) (1697/131072) (by norm_num) hx7
  have hc7r : (-103988443/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65291351/2500000000) := cos_encl2 _ (3297/2048) (isub (-103988443/2000000000) (-65291351/2500000000) (imul_py (-195285089/5000000000) (-390537441/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-129372037/10000000000) (129372037/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4993237797/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9997426581/10000000000) := sin_encl2 _ (3297/2048) (iadd (4993237797/5000000000) (9997426581/10000000000) (imul_nn (9991532339/10000000000) (2498092459/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1011349/2000000000) (1011349/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-103988443/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-65291351/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4993237797/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9997426581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-92462771/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-18021149/2000000000) := imul_px (-92462771/5000000000) (-18021149/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1722737421/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3555740369/10000000000) := imul_nn (1722737421/5000000000) (3555740369/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1944740137/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (327022373/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4215767017/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2428495623/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp154 rp155 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58554994372187591593/2048000000000000000) := imul_nn (14624712362627710733/512000000000000000) (58554994372187591593/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1798873/524288) (1813287/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7055/2048) (7207/524288) (by norm_num) hx8
  have hc8r : (-2396203061/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1900363251/2000000000) := cos_encl2 _ (7055/2048) (isub (-2396203061/2500000000) (-1900363251/2000000000) (imul_py (-9543765097/10000000000) (-4771431701/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-41047147/10000000000) (41047147/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-779312499/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356823211/1250000000) := sin_encl2 _ (7055/2048) (iadd (-779312499/2500000000) (-356823211/1250000000) (imul_py (-373257363/1250000000) (-149288839/500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-32797773/2500000000) (32797773/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2396203061/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1900363251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-779312499/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-356823211/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3175537613/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-47615581/156250000) := imul_px (-3175537613/10000000000) (-47615581/156250000) hp8 hc8 (by norm_num)
  have hi8 : (-258193493/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-915515113/10000000000) := imul_px (-258193493/2500000000) (-915515113/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-307699369/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-2156091/50000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (636598609/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3941476133/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp156 rp157 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61871646873235708649/2048000000000000000) := imul_nn (3863270113099763093/128000000000000000) (61871646873235708649/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1323545/262144) (1331175/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5185/1024) (3815/262144) (by norm_num) hx9
  have hc9r : (3302175081/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3575845711/10000000000) := cos_encl2 _ (5185/1024) (isub (3302175081/10000000000) (3575845711/10000000000) (imul_nn (3438828297/10000000000) (687838499/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-4270413/312500000) (4270413/312500000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9440043089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4669473553/5000000000) := sin_encl2 _ (5185/1024) (iadd (-9440043089/10000000000) (-4669473553/5000000000) (imul_py (-9389992279/10000000000) (-2347249479/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-5005081/1000000000) (5005081/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3302175081/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3575845711/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9440043089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4669473553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (992998323/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (556426251/5000000000) := imul_nn (992998323/10000000000) (556426251/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2937871601/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2808318333/10000000000) := imul_px (-2937871601/10000000000) (-2808318333/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-237799153/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (340817151/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (61280361/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (5665789/50000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp158 rp159 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32419246816822229571/1024000000000000000) := imul_nn (1619408095902054263/51200000000000000) (32419246816822229571/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (255745/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (117/512) (16129/1048576) (by norm_num) hx10
  have hc10r : (303251259/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9774881991/10000000000) := cos_encl2 _ (117/512) (isub (303251259/312500000) (9774881991/10000000000) (imul_nn (1947777003/2000000000) (608752329/625000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-34844727/10000000000) (34844727/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2115232447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1207569651/5000000000) := sin_encl2 _ (117/512) (iadd (2115232447/10000000000) (1207569651/5000000000) (imul_nn (56626297/250000000) (2265319869/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-149819433/10000000000) (149819433/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (303251259/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9774881991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2115232447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1207569651/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2754719287/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (575296457/2000000000) := imul_nn (2754719287/10000000000) (575296457/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (150114577/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (355354951/5000000000) := imul_nn (150114577/2500000000) (355354951/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1258460067/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3558116587/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (105697469/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (921933851/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp160 rp161 h1 h2
  have hx11r : (8432198726792176661/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67522332986754446817/2048000000000000000) := imul_nn (8432198726792176661/256000000000000000) (67522332986754446817/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1596145/1048576) (1629455/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1575/1024) (16655/1048576) (by norm_num) hx11
  have hc11r : (84127409/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30362191/625000000) := cos_encl2 _ (1575/1024) (isub (84127409/5000000000) (30362191/625000000) (imul_nn (327004309/10000000000) (65409113/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-158749491/10000000000) (158749491/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9988195273/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999845241/10000000000) := sin_encl2 _ (1575/1024) (iadd (9988195273/10000000000) (9999845241/10000000000) (imul_nn (2498347471/2500000000) (999465063/1000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-5194611/10000000000) (5194611/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (84127409/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (30362191/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9988195273/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9999845241/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (9067459/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (67949061/5000000000) := imul_nn (9067459/2000000000) (67949061/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (4306209/16000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1398697009/5000000000) := imul_nn (4306209/16000000) (1398697009/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2562257429/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3694014709/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3536960377/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (116031543/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp162 rp163 h1 h2
  have hx12r : (17476348467952414079/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (69972486351405437987/2048000000000000000) := imul_nn (17476348467952414079/512000000000000000) (69972486351405437987/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1424721/524288) (1441967/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5599/2048) (8623/524288) (by norm_num) hx12
  have hc12r : (-9245541783/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56961709/62500000) := cos_encl2 _ (5599/2048) (isub (-9245541783/10000000000) (-56961709/62500000) (imul_py (-4590164223/5000000000) (-9179086777/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-65213337/10000000000) (65213337/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (762703539/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4116032941/10000000000) := sin_encl2 _ (5599/2048) (iadd (762703539/2000000000) (4116032941/10000000000) (imul_nn (158580287/400000000) (3965043461/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-3774737/250000000) (3774737/250000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9245541783/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-56961709/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (762703539/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4116032941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-246954847/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-234166873/1000000000) := imul_px (-246954847/1000000000) (-234166873/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (30619511/312500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1099421007/10000000000) := imul_nn (30619511/312500000) (1099421007/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (92708959/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1352345979/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4516784729/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5740682727/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp164 rp165 h1 h2
  have hx13r : (18039288831020392767/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7222640895678456637/204800000000000000) := imul_nn (18039288831020392767/512000000000000000) (7222640895678456637/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4002473/1048576) (4037975/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1963/512) (17751/1048576) (by norm_num) hx13
  have hc13r : (-3902641583/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7588041719/10000000000) := cos_encl2 _ (1963/512) (isub (-3902641583/5000000000) (-7588041719/10000000000) (imul_py (-769721391/1000000000) (-307844439/400000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-13508657/1250000000) (13508657/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6514103271/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6252581303/10000000000) := sin_encl2 _ (1963/512) (iadd (-6514103271/10000000000) (-6252581303/10000000000) (imul_py (-1276759931/2000000000) (-6382884919/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-1017997/78125000) (1017997/78125000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3902641583/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7588041719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6514103271/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6252581303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1998050933/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-186612903/1000000000) := imul_px (-1998050933/10000000000) (-186612903/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-20844071/125000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-153769891/1000000000) := imul_px (-20844071/125000000) (-153769891/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-952670987/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-513783051/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2849259049/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4202983817/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp166 rp167 h1 h2
  have hx14r : (232006127489718907/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9289151918082653021/256000000000000000) := imul_nn (232006127489718907/6400000000000000) (9289151918082653021/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5069893/1048576) (5106619/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (4969/1024) (18363/1048576) (by norm_num) hx14
  have hc14r : (1223296923/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1570323407/10000000000) := cos_encl2 _ (4969/1024) (isub (1223296923/10000000000) (1570323407/10000000000) (imul_nn (698351531/5000000000) (349229317/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-173406139/10000000000) (173406139/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9926413687/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9875968783/10000000000) := sin_encl2 _ (4969/1024) (iadd (-9926413687/10000000000) (-9875968783/10000000000) (imul_py (-4950975211/5000000000) (-618777003/625000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-4892653/2000000000) (4892653/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1223296923/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1570323407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9926413687/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9875968783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (288896839/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (386463811/10000000000) := imul_nn (288896839/10000000000) (386463811/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2442936051/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-583083329/2500000000) := imul_px (-2442936051/10000000000) (-583083329/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-323289027/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-3182981/250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (203161499/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1870650501/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (5769153/1000000000) (378854329/5000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (223255441/400000000) (12860265493/5000000000) hT hI14 (by norm_num)
  have e3 := icmul (2022277873/5000000000) (2705246677/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (9683633301/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (15944366499/5000000000) := iadd (9683633301/10000000000) (15944366499/5000000000) (iadd (1127815511/2000000000) (6619559911/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-22225331327/10000000000) (-1748898857/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-876867423/10000000000) (-46028777/2500000000) hM hI14 (by norm_num)
  have f3 := icmul (-17100552357/5000000000) (-4081583303/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (2122290041/2000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (52076677/15625000) := isub (2122290041/2000000000) (52076677/15625000) (isub (-22041216219/10000000000) (-436015717/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-5661091/312500000) (-6545319/500000000) hM hr14 (by norm_num)
  have u2 := imul_px (-16794588931/5000000000) (-1281507829/400000000) hT hi14 (by norm_num)
  have hY := iadd (-16885166387/5000000000) (-6433720421/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1984190887/5000000000) (5313688699/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (1056838533/10000000000) (572563137/5000000000) hM hi14 (by norm_num)
  have hYI := isub (5646511/20000000) (2128425083/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-473263550401/2500000000) (-944637165069/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4292602539/5000000000) (12890167237/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-73159694119/10000000000) (-27290269099/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-125959417/400000000) (-1001177991/5000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-9538584943/1250000000) (-2829144709/500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (12401193/500000000) (124539579/2500000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (110160436581/2500000000) (11561525889/250000000) hw hi14 (by norm_num)
  have hZI := isub (-4622130117/100000000) (-55017948501/1250000000) g3 g4 (by norm_num)
  have hPR2 : (12656858011/5000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (12109274111/2500000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1146351439/2000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (29297543221/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12656858011/5000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1146351439/2000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (17/32) (35/64) (28159/2048) (2064475/8388608) (12656858011/5000000000) (1146351439/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (28159/2048) ≤ t) (h4 : t ≤ (14093/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28159/2048) ≤ t ∧ t ≤ (14093/1024) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp142 rp143 h1 h2
  have hx2r : (9759165728680637613/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4884261607821916781/512000000000000000) := imul_nn (9759165728680637613/1024000000000000000) (4884261607821916781/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3404987/1048576) (3414853/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1665/512) (4933/1048576) (by norm_num) hx2
  have hc2r : (-2486086491/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9933873277/10000000000) := cos_encl2 _ (1665/512) (isub (-2486086491/2500000000) (-9933873277/10000000000) (imul_py (-1987832923/2000000000) (-4969527313/5000000000) pt42.1 hd2.1 (by norm_num)) (imul_nx (-5181349/10000000000) (5181349/10000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1148124421/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13182439/125000000) := sin_encl2 _ (1665/512) (iadd (-1148124421/10000000000) (-13182439/125000000) (imul_py (-220273173/2000000000) (-275338419/2500000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-11689639/2500000000) (11689639/2500000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2486086491/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9933873277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1148124421/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-13182439/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6881040803/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6799746707/10000000000) := imul_px (-6881040803/10000000000) (-6799746707/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-794450537/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-180467867/2500000000) := imul_px (-794450537/10000000000) (-180467867/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3118959197/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3200253293/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-794450537/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-180467867/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp144 rp145 h1 h2
  have hx3r : (15467911718289532651/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15482742984212202907/1024000000000000000) := imul_nn (15467911718289532651/1024000000000000000) (15482742984212202907/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2662345/1048576) (2677815/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5215/2048) (7735/1048576) (by norm_num) hx3
  have hc3r : (-2080422499/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4119372887/5000000000) := cos_encl2 _ (5215/2048) (isub (-2080422499/2500000000) (-4119372887/5000000000) (imul_py (-828033053/1000000000) (-207002631/250000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-20679733/5000000000) (20679733/5000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5545559051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2833937073/5000000000) := sin_encl2 _ (5215/2048) (iadd (5545559051/10000000000) (2833937073/5000000000) (imul_nn (1401660081/2500000000) (5606792873/10000000000) pt43.2 hd3.1 (by norm_num)) (imul_nx (-61081273/10000000000) (61081273/10000000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2080422499/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4119372887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5545559051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2833937073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4642383259/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1129471613/2500000000) := imul_px (-4642383259/10000000000) (-1129471613/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (3041021873/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (316191111/1000000000) := imul_nn (3041021873/10000000000) (316191111/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-761712031/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1317633159/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (280821417/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1220019821/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp146 rp147 h1 h2
  have hx4r : (19518331457374369161/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (976852321563757627/51200000000000000) := imul_nn (19518331457374369161/1024000000000000000) (976852321563757627/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (55269/262144) (60187/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (451/2048) (2459/262144) (by norm_num) hx4
  have hc4r : (1217198217/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1955799153/2000000000) := cos_encl2 _ (451/2048) (isub (1217198217/1250000000) (1955799153/2000000000) (imul_nn (1951615217/2000000000) (1219813177/1250000000) pt44.1 hd4.1 (by norm_num)) (imul_px (-20490349/10000000000) (20490349/10000000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1046379313/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2275930941/10000000000) := sin_encl2 _ (451/2048) (iadd (1046379313/5000000000) (2275930941/10000000000) (imul_nn (2184296731/10000000000) (546098209/2500000000) pt44.2 hd4.1 (by norm_num)) (imul_px (-18307621/2000000000) (18307621/2000000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1217198217/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1955799153/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1046379313/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2275930941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4562465377/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4682200647/10000000000) := imul_nn (4562465377/10000000000) (4682200647/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (98054477/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (544859901/5000000000) := imul_nn (98054477/1000000000) (544859901/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (607808263/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (52571367/156250000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1613558053/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (882439861/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp148 rp149 h1 h2
  have hx5r : (45320162176205549553/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2268180849994631407/102400000000000000) := imul_nn (45320162176205549553/2048000000000000000) (2268180849994631407/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3438727/1048576) (3460985/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3369/1024) (11129/1048576) (by norm_num) hx5
  have hc5r : (-1238214747/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9873765999/10000000000) := cos_encl2 _ (3369/1024) (isub (-1238214747/1250000000) (-9873765999/10000000000) (imul_py (-1236252563/1250000000) (-9889463471/10000000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-245273/156250000) (245273/156250000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1583985223/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1373967611/10000000000) := sin_encl2 _ (3369/1024) (iadd (-1583985223/10000000000) (-1373967611/10000000000) (imul_py (-1479018069/10000000000) (-295786953/2000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-52483577/5000000000) (52483577/5000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1238214747/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9873765999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1583985223/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1373967611/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-842535621/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4094807027/10000000000) := imul_px (-842535621/2000000000) (-4094807027/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-673633137/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-569806113/10000000000) := imul_px (-673633137/10000000000) (-569806113/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-117363679/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-730239539/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2553482969/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2959953331/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp150 rp151 h1 h2
  have hx6r : (50454154893966500239/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5050253239968704377/204800000000000000) := imul_nn (50454154893966500239/2048000000000000000) (5050253239968704377/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6066867/1048576) (6092109/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5937/1024) (12621/1048576) (by norm_num) hx6
  have hc6r : (4394201227/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1780268587/2000000000) := cos_encl2 _ (5937/1024) (isub (4394201227/5000000000) (1780268587/2000000000) (imul_nn (552784521/625000000) (8845193053/10000000000) pt46.1 hd6.1 (by norm_num)) (imul_nx (-28074941/5000000000) (28074941/5000000000) pt46.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4771499497/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1139558591/2500000000) := sin_encl2 _ (5937/1024) (iadd (-4771499497/10000000000) (-1139558591/2500000000) (imul_py (-4665035891/10000000000) (-466469797/1000000000) pt46.2 hd6.1 (by norm_num)) (imul_px (-53231803/5000000000) (53231803/5000000000) pt46.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4394201227/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1780268587/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4771499497/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1139558591/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (329881747/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (859019203/2500000000) := imul_nn (329881747/1000000000) (859019203/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-230235467/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-213872533/1250000000) := imul_px (-230235467/1250000000) (-213872533/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (53129517/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2705837273/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (711599233/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1248973067/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp152 rp153 h1 h2
  have hx7r : (54794883887222258261/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6855927932662270743/256000000000000000) := imul_nn (54794883887222258261/2048000000000000000) (6855927932662270743/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (850539/524288) (864149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3349/2048) (6805/524288) (by norm_num) hx7
  have hc7r : (-193413769/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514549751/10000000000) := cos_encl2 _ (3349/2048) (isub (-193413769/2500000000) (-514549751/10000000000) (imul_py (-644129543/10000000000) (-161018821/2500000000) pt47.1 hd7.1 (by norm_num)) (imul_px (-129525533/10000000000) (129525533/10000000000) pt47.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9970032219/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987593779/10000000000) := sin_encl2 _ (3349/2048) (iadd (9970032219/10000000000) (9987593779/10000000000) (imul_nn (77956193/78125000) (4989616647/5000000000) pt47.2 hd7.1 (by norm_num)) (imul_nx (-1672097/2000000000) (1672097/2000000000) pt47.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-193413769/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514549751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9970032219/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9987593779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-27516247/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-44381729/2500000000) := imul_px (-27516247/1000000000) (-44381729/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (1719900823/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (177612159/500000000) := imul_nn (1719900823/5000000000) (177612159/500000000) hp7 hs7 (by norm_num)
  have hS7 : (185001821/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2528310357/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4151400879/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4801216247/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp154 rp155 h1 h2
  have hx8r : (58554994372136173259/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29305569646906485611/1024000000000000000) := imul_nn (58554994372136173259/2048000000000000000) (29305569646906485611/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (453293/131072) (456915/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7111/2048) (1811/131072) (by norm_num) hx8
  have hc8r : (-4751702641/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4706403539/5000000000) := cos_encl2 _ (7111/2048) (isub (-4751702641/5000000000) (-4706403539/5000000000) (imul_py (-4729278801/5000000000) (-4728827379/5000000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-140149/31250000) (140149/31250000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3376559789/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3114875329/10000000000) := sin_encl2 _ (7111/2048) (iadd (-3376559789/10000000000) (-3114875329/10000000000) (imul_py (-3245872473/10000000000) (-649112529/2000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-32671829/2500000000) (32671829/2500000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4751702641/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4706403539/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3376559789/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3114875329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-393570841/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1509425199/5000000000) := imul_px (-393570841/1250000000) (-1509425199/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1118685723/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-998994513/10000000000) := imul_px (-1118685723/10000000000) (-998994513/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-649274259/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-490540041/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (758178789/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1901110867/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp156 rp157 h1 h2
  have hx9r : (15467911718296065539/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30965485968411905323/1024000000000000000) := imul_nn (15467911718296065539/512000000000000000) (30965485968411905323/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2662111/524288) (2677537/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10429/2048) (7713/524288) (by norm_num) hx9
  have hc9r : (3571214169/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1922432773/5000000000) := cos_encl2 _ (10429/2048) (isub (3571214169/10000000000) (1922432773/5000000000) (imul_nn (1853919609/5000000000) (3708240497/10000000000) pt49.1 hd9.1 (by norm_num)) (imul_nx (-136625049/10000000000) (136625049/10000000000) pt49.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9341584747/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4615736551/5000000000) := sin_encl2 _ (10429/2048) (iadd (-9341584747/10000000000) (-4615736551/5000000000) (imul_py (-9287031411/10000000000) (-4643013219/5000000000) pt49.2 hd9.1 (by norm_num)) (imul_px (-6819167/1250000000) (6819167/1250000000) pt49.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3571214169/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1922432773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9341584747/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4615736551/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (107390117/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (74785949/625000000) := imul_nn (107390117/1000000000) (74785949/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-2907230007/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-555199957/2000000000) := imul_px (-2907230007/10000000000) (-555199957/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-56161837/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (706035143/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (125485149/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1026221949/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp158 rp159 h1 h2
  have hx10r : (6483849363359298449/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16225165857788830617/512000000000000000) := imul_nn (6483849363359298449/204800000000000000) (16225165857788830617/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (127659/524288) (143701/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (265/1024) (8021/524288) (by norm_num) hx10
  have hc10r : (1925344637/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (970615707/1000000000) := cos_encl2 _ (265/1024) (isub (1925344637/2000000000) (970615707/1000000000) (imul_nn (386634979/400000000) (483350289/500000000) pt50.1 hd10.1 (by norm_num)) (imul_px (-3915129/1000000000) (3915129/1000000000) pt50.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (482181553/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2706995267/10000000000) := sin_encl2 _ (265/1024) (iadd (482181553/2000000000) (2706995267/10000000000) (imul_nn (2558801773/10000000000) (2559101259/10000000000) pt50.2 hd10.1 (by norm_num)) (imul_px (-18486751/1250000000) (18486751/1250000000) pt50.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1925344637/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (970615707/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (482181553/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2706995267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (546554203/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2856258407/10000000000) := imul_nn (546554203/2000000000) (2856258407/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (684392677/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (398297593/5000000000) := imul_nn (684392677/10000000000) (398297593/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2508123667/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (71245871/200000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (404938913/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (364563427/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp160 rp161 h1 h2
  have hx11r : (33761166493351472003/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33793538079560013459/1024000000000000000) := imul_nn (33761166493351472003/1024000000000000000) (33793538079560013459/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (407361/262144) (415679/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (3215/2048) (4159/262144) (by norm_num) hx11
  have hc11r : (-148933331/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (21046783/1250000000) := cos_encl2 _ (3215/2048) (isub (-148933331/10000000000) (21046783/1250000000) (imul_nn (4859927/5000000000) (9721079/10000000000) pt51.1 hd11.1 (by norm_num)) (imul_px (-31730637/2000000000) (31730637/2000000000) pt51.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9998582503/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000029901/2000000000) := sin_encl2 _ (3215/2048) (iadd (9998582503/10000000000) (2000029901/2000000000) (imul_nn (2499684183/2500000000) (2499998819/2500000000) pt51.2 hd11.1 (by norm_num)) (imul_px (-154229/10000000000) (154229/10000000000) pt51.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-148933331/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (21046783/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9998582503/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000029901/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-20831583/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (9420329/2000000000) := imul_px (-20831583/5000000000) (9420329/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (336772441/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1398739567/5000000000) := imul_nn (336772441/1250000000) (1398739567/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2466460501/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (721879039/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1752028677/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4620296269/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp162 rp163 h1 h2
  have hx12r : (69972486351353907017/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35019789415474869049/1024000000000000000) := imul_nn (69972486351353907017/2048000000000000000) (35019789415474869049/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2883699/1048576) (2918285/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2833/1024) (17293/1048576) (by norm_num) hx12
  have hc12r : (-4682756373/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9243439539/10000000000) := cos_encl2 _ (2833/1024) (isub (-4682756373/5000000000) (-9243439539/10000000000) (imul_py (-186102177/200000000) (-1860768687/2000000000) pt52.1 hd12.1 (by norm_num)) (imul_px (-7550487/1250000000) (7550487/1250000000) pt52.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (109646421/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (152644049/400000000) := sin_encl2 _ (2833/1024) (iadd (109646421/312500000) (152644049/400000000) (imul_nn (228884019/625000000) (3662642393/10000000000) pt52.2 hd12.1 (by norm_num)) (imul_nx (-9591177/625000000) (9591177/625000000) pt52.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4682756373/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9243439539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (109646421/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (152644049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-625398387/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1187479367/5000000000) := imul_px (-625398387/2500000000) (-1187479367/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (90150243/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1019307161/10000000000) := imul_nn (90150243/1000000000) (1019307161/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-35133047/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1234436461/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (550694973/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (563960343/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp164 rp165 h1 h2
  have hx13r : (72226408956733007241/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3614783129471802599/102400000000000000) := imul_nn (72226408956733007241/2048000000000000000) (3614783129471802599/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (504713/131072) (509175/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7921/2048) (2231/131072) (by norm_num) hx13
  have hc13r : (-1897704657/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7363712589/10000000000) := cos_encl2 _ (7921/2048) (isub (-1897704657/2500000000) (-7363712589/10000000000) (imul_py (-1869451807/2500000000) (-7476723989/10000000000) pt53.1 hd13.1 (by norm_num)) (imul_nx (-565057/50000000) (565057/50000000) pt53.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6766738837/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25434433/39062500) := sin_encl2 _ (7921/2048) (iadd (-6766738837/10000000000) (-25434433/39062500) (imul_py (-331972887/500000000) (-1327699189/2000000000) pt53.2 hd13.1 (by norm_num)) (imul_nx (-127281097/10000000000) (127281097/10000000000) pt53.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1897704657/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7363712589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6766738837/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-25434433/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-971575401/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-181095971/1000000000) := imul_px (-971575401/5000000000) (-181095971/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-866098549/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-400326181/2500000000) := imul_px (-866098549/5000000000) (-400326181/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1978283849/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-576523249/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1336681343/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2019149353/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp166 rp167 h1 h2
  have hx14r : (928915191807620461/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4649029368285053767/128000000000000000) := imul_nn (928915191807620461/25600000000000000) (4649029368285053767/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5106347/1048576) (5142869/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10009/2048) (18261/1048576) (by norm_num) hx14
  have hc14r : (783764897/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1910785747/10000000000) := cos_encl2 _ (10009/2048) (isub (783764897/5000000000) (1910785747/10000000000) (imul_nn (347805179/2000000000) (869644823/5000000000) pt54.1 hd14.1 (by norm_num)) (imul_nx (-171496101/10000000000) (171496101/10000000000) pt54.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4938935913/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-613487431/625000000) := sin_encl2 _ (10009/2048) (iadd (-4938935913/5000000000) (-613487431/625000000) (imul_py (-1969516403/2000000000) (-9846088707/10000000000) pt54.2 hd14.1 (by norm_num)) (imul_px (-30289811/10000000000) (30289811/10000000000) pt54.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (783764897/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1910785747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4938935913/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-613487431/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (370191729/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (470253159/10000000000) := imul_nn (370191729/10000000000) (470253159/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-607747419/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1159061723/5000000000) := imul_px (-607747419/2500000000) (-1159061723/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-40202303/250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-10627009/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (24237301/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (86008763/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp168 rp169 h1 h2
  have hx15r : (76255985612810690089/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149080279234945487/4000000000000000) := imul_nn (76255985612810690089/2048000000000000000) (149080279234945487/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3050537/524288) (3069399/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (11953/2048) (9431/524288) (by norm_num) hx15
  have hc15r : (2234835593/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9096235877/10000000000) := cos_encl2 _ (11953/2048) (isub (2234835593/2500000000) (9096235877/10000000000) (imul_nn (9017059581/10000000000) (2254629667/2500000000) pt55.1 hd15.1 (by norm_num)) (imul_nx (-77717209/10000000000) (77717209/10000000000) pt55.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1120670191/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25984549/62500000) := sin_encl2 _ (11953/2048) (iadd (-1120670191/2500000000) (-25984549/62500000) (imul_py (-4320453801/10000000000) (-4319754803/10000000000) pt55.2 hd15.1 (by norm_num)) (imul_px (-162226963/10000000000) (162226963/10000000000) pt55.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2234835593/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9096235877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1120670191/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-25984549/62500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (508241853/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1079030003/5000000000) := imul_nn (508241853/2500000000) (1079030003/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-132938149/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-945496689/10000000000) := imul_px (-132938149/1250000000) (-945496689/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (106218823/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (512947479/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-410566091/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (774678571/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-240444131/2500000000) (-12032601/625000000) hM hS15 (by norm_num)
  have e2 := imul_px (-11300992033/10000000000) (5330832569/5000000000) hT hI15 (by norm_num)
  have e3 := icmul (1524725559/500000000) (3237090009/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (18231742623/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (10710010903/2500000000) := iadd (18231742623/10000000000) (10710010903/2500000000) (iadd (-12262768557/10000000000) (5234571761/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2920913903/5000000000) (1411907973/500000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-363130581/10000000000) (384905711/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-398814447/250000000) (-2836490067/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (1963937243/1000000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (44553867921/10000000000) := isub (1963937243/1000000000) (44553867921/10000000000) (isub (1091384419/2000000000) (28601290041/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-252897657/2500000000) (-460594179/5000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-14636697921/10000000000) (-2600023561/2000000000) hT hi15 (by norm_num)
  have hY := iadd (-15648288549/10000000000) (-13921306163/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5590461851/2000000000) (29700722329/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (428428187/10000000000) (498518059/10000000000) hM hi15 (by norm_num)
  have hYI := isub (6863447799/2500000000) (14636147071/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1896681299211/10000000000) (-946448975801/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1074180603/1250000000) (1612815857/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-102328801399/2500000000) (-48102498123/1250000000) hw hr15 (by norm_num)
  have g2 := imul_px (-1372190431/10000000000) (-406253681/5000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-410687396027/10000000000) (-192816246173/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (27297177/156250000) (2784442719/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (35794574917/2000000000) (201713040929/10000000000) hw hi15 (by norm_num)
  have hZI := isub (-199966021601/10000000000) (-88094215933/5000000000) g3 g4 (by norm_num)
  have hPR2 : (22910799059/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (758152893/156250000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (486537877/1250000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (14924073851/5000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (22910799059/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (486537877/1250000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (17/32) (35/64) (14093/1024) (1990177/8388608) (22910799059/10000000000) (486537877/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (28159/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (28159/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp170 rp171 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9759165728706262303/1024000000000000000) := imul_nn (2437452060435772731/256000000000000000) (9759165728706262303/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1697697/524288) (1702495/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6641/2048) (2399/524288) (by norm_num) hx2
  have hc2r : (-1244196489/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4972116461/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244196489/1250000000) (-4972116461/5000000000) (imul_py (-4974477247/5000000000) (-497442517/500000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2308709/5000000000) (2308709/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1054634469/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-192715291/2000000000) := sin_encl2 _ (6641/2048) (iadd (-1054634469/10000000000) (-192715291/2000000000) (imul_py (-201822149/2000000000) (-1009100179/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-11380931/2500000000) (11380931/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1244196489/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4972116461/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1054634469/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-192715291/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6813233411/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6733514569/10000000000) := imul_px (-6813233411/10000000000) (-6733514569/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-360949359/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-163116053/2500000000) := imul_px (-360949359/5000000000) (-163116053/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3186766589/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3266485431/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-360949359/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-163116053/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp172 rp173 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30935823436630342841/2048000000000000000) := imul_nn (3863270113098131437/256000000000000000) (30935823436630342841/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323545/524288) (1331175/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5185/2048) (3815/524288) (by norm_num) hx3
  have hc3r : (-4119495281/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8155421113/10000000000) := cos_encl2 _ (5185/2048) (isub (-4119495281/5000000000) (-8155421113/10000000000) (imul_py (-4098657173/5000000000) (-8197097329/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-5209527/1250000000) (5209527/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (566768123/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5787128953/10000000000) := sin_encl2 _ (5185/2048) (iadd (566768123/1000000000) (5787128953/10000000000) (imul_nn (1431832319/2500000000) (5727480907/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-29824023/5000000000) (29824023/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4119495281/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8155421113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (566768123/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5787128953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4518023143/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4396079961/10000000000) := imul_px (-4518023143/10000000000) (-4396079961/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3055094217/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (634698689/2000000000) := imul_nn (3055094217/10000000000) (634698689/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-665628277/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-112959453/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2333195499/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2521029233/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp174 rp175 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1951833145740002201/102400000000000000) := imul_nn (4874904120874815807/256000000000000000) (1951833145740002201/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (12647/65536) (13849/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (207/1024) (601/65536) (by norm_num) hx4
  have hc4r : (1955510171/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907393483/5000000000) := cos_encl2 _ (207/1024) (isub (1955510171/2000000000) (4907393483/5000000000) (imul_nn (153061921/156250000) (9796374877/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18412089/10000000000) (18412089/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917822427/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2097582797/10000000000) := sin_encl2 _ (207/1024) (iadd (1917822427/10000000000) (2097582797/10000000000) (imul_nn (2007660399/10000000000) (80309793/400000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-22459493/2500000000) (22459493/2500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1955510171/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4907393483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917822427/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2097582797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4483025403/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2299320151/5000000000) := imul_nn (4483025403/10000000000) (2299320151/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (879325179/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (491402861/5000000000) := imul_nn (879325179/10000000000) (491402861/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3151768849/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (867261443/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1606260339/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (700766991/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp176 rp177 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4532016217625688341/204800000000000000) := imul_nn (11319176838142463511/512000000000000000) (4532016217625688341/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (106765/32768) (107475/32768) hx5r (by norm_num)
  have hd5 := dtrig _ (6695/2048) (355/32768) (by norm_num) hx5
  have hc5r : (-2483165563/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9904539589/10000000000) := cos_encl2 _ (6695/2048) (isub (-2483165563/2500000000) (-9904539589/10000000000) (imul_py (-4959445983/5000000000) (-79346479/80000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-6885143/5000000000) (6885143/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-344628559/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-232704449/2000000000) := sin_encl2 _ (6695/2048) (iadd (-344628559/2500000000) (-232704449/2000000000) (imul_py (-1271055537/10000000000) (-79436309/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-107458699/10000000000) (107458699/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2483165563/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9904539589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-344628559/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-232704449/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1029808799/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4005562201/10000000000) := imul_px (-1029808799/2500000000) (-4005562201/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-285846041/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-235273971/5000000000) := imul_px (-285846041/5000000000) (-235273971/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-967466347/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-536516429/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (660207149/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3033287013/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp178 rp179 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10090830978803572451/409600000000000000) := imul_nn (12601444347074341993/512000000000000000) (10090830978803572451/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1510621/262144) (1516835/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5913/1024) (3107/262144) (by norm_num) hx6
  have hc6r : (4337545329/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8791169903/10000000000) := cos_encl2 _ (5913/1024) (isub (4337545329/5000000000) (8791169903/10000000000) (imul_nn (873282357/1000000000) (8733436991/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3608307/625000000) (3608307/625000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4974555897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4767191753/10000000000) := sin_encl2 _ (5913/1024) (iadd (-4974555897/10000000000) (-4767191753/10000000000) (imul_py (-1217761223/2500000000) (-2435351379/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-20702201/2000000000) (20702201/2000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4337545329/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8791169903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4974555897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4767191753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3166385421/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3299858881/10000000000) := imul_nn (3166385421/10000000000) (3299858881/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1867252327/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-435003133/2500000000) := imul_px (-1867252327/10000000000) (-435003133/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1099459537/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (690835613/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (773576269/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1293274481/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp180 rp181 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13698720971818412109/512000000000000000) := imul_nn (13685586078299447507/512000000000000000) (13698720971818412109/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (209311/131072) (212705/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3297/2048) (1697/131072) (by norm_num) hx7
  have hc7r : (-103988443/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65291351/2500000000) := cos_encl2 _ (3297/2048) (isub (-103988443/2000000000) (-65291351/2500000000) (imul_py (-195285089/5000000000) (-390537441/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-129372037/10000000000) (129372037/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4993237797/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9997426581/10000000000) := sin_encl2 _ (3297/2048) (iadd (4993237797/5000000000) (9997426581/10000000000) (imul_nn (9991532339/10000000000) (2498092459/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-1011349/2000000000) (1011349/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-103988443/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-65291351/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4993237797/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9997426581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-44846887/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-3496293/400000000) := imul_px (-44846887/2500000000) (-3496293/400000000) hp7 hc7 (by norm_num)
  have hi7 : (417786539/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3449256067/10000000000) := imul_nn (417786539/1250000000) (3449256067/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1009765763/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2675935127/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4115868581/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1185632637/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp182 rp183 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58554994372187591593/2048000000000000000) := imul_nn (14624712362627710733/512000000000000000) (58554994372187591593/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1798873/524288) (1813287/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7055/2048) (7207/524288) (by norm_num) hx8
  have hc8r : (-2396203061/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1900363251/2000000000) := cos_encl2 _ (7055/2048) (isub (-2396203061/2500000000) (-1900363251/2000000000) (imul_py (-9543765097/10000000000) (-4771431701/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-41047147/10000000000) (41047147/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-779312499/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356823211/1250000000) := sin_encl2 _ (7055/2048) (iadd (-779312499/2500000000) (-356823211/1250000000) (imul_py (-373257363/1250000000) (-149288839/500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-32797773/2500000000) (32797773/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2396203061/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1900363251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-779312499/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-356823211/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1537009147/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1474987473/5000000000) := imul_px (-1537009147/5000000000) (-1474987473/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-12496963/125000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-886247011/10000000000) := imul_px (-12496963/125000000) (-886247011/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-65905423/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-274039819/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3116111541/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3856283537/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp184 rp185 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61871646873235708649/2048000000000000000) := imul_nn (3863270113099763093/128000000000000000) (61871646873235708649/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1323545/262144) (1331175/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5185/1024) (3815/262144) (by norm_num) hx9
  have hc9r : (3302175081/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3575845711/10000000000) := cos_encl2 _ (5185/1024) (isub (3302175081/10000000000) (3575845711/10000000000) (imul_nn (3438828297/10000000000) (687838499/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-4270413/312500000) (4270413/312500000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9440043089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4669473553/5000000000) := sin_encl2 _ (5185/1024) (iadd (-9440043089/10000000000) (-4669473553/5000000000) (imul_py (-9389992279/10000000000) (-2347249479/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-5005081/1000000000) (5005081/1000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3302175081/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3575845711/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9440043089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4669473553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (479742763/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1075294989/10000000000) := imul_nn (479742763/5000000000) (1075294989/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2838721759/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2713540123/10000000000) := imul_px (-2838721759/10000000000) (-2713540123/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-47500621/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (80125517/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (138694891/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (571371707/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp186 rp187 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32419246816822229571/1024000000000000000) := imul_nn (1619408095902054263/51200000000000000) (32419246816822229571/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (255745/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (117/512) (16129/1048576) (by norm_num) hx10
  have hc10r : (303251259/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9774881991/10000000000) := cos_encl2 _ (117/512) (isub (303251259/312500000) (9774881991/10000000000) (imul_nn (1947777003/2000000000) (608752329/625000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-34844727/10000000000) (34844727/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2115232447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1207569651/5000000000) := sin_encl2 _ (117/512) (iadd (2115232447/10000000000) (1207569651/5000000000) (imul_nn (56626297/250000000) (2265319869/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-149819433/10000000000) (149819433/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (303251259/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9774881991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2115232447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1207569651/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2657371843/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2774832279/10000000000) := imul_nn (2657371843/10000000000) (2774832279/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (579239057/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (685594619/10000000000) := imul_nn (579239057/10000000000) (685594619/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2562370601/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3576087449/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (856628839/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1828338033/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp188 rp189 h1 h2
  have hx11r : (8432198726792176661/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67522332986754446817/2048000000000000000) := imul_nn (8432198726792176661/256000000000000000) (67522332986754446817/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1596145/1048576) (1629455/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1575/1024) (16655/1048576) (by norm_num) hx11
  have hc11r : (84127409/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30362191/625000000) := cos_encl2 _ (1575/1024) (isub (84127409/5000000000) (30362191/625000000) (imul_nn (327004309/10000000000) (65409113/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-158749491/10000000000) (158749491/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9988195273/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999845241/10000000000) := sin_encl2 _ (1575/1024) (iadd (9988195273/10000000000) (9999845241/10000000000) (imul_nn (2498347471/2500000000) (999465063/1000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-5194611/10000000000) (5194611/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (84127409/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (30362191/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9988195273/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9999845241/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (5458759/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (13090061/1000000000) := imul_nn (5458759/1250000000) (13090061/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (2592408451/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2694522761/10000000000) := imul_nn (2592408451/10000000000) (2694522761/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2606040673/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3706988059/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (344903729/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2261430397/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp190 rp191 h1 h2
  have hx12r : (17476348467952414079/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (69972486351405437987/2048000000000000000) := imul_nn (17476348467952414079/512000000000000000) (69972486351405437987/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1424721/524288) (1441967/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5599/2048) (8623/524288) (by norm_num) hx12
  have hc12r : (-9245541783/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56961709/62500000) := cos_encl2 _ (5599/2048) (isub (-9245541783/10000000000) (-56961709/62500000) (imul_py (-4590164223/5000000000) (-9179086777/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-65213337/10000000000) (65213337/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (762703539/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4116032941/10000000000) := sin_encl2 _ (5599/2048) (iadd (762703539/2000000000) (4116032941/10000000000) (imul_nn (158580287/400000000) (3965043461/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-3774737/250000000) (3774737/250000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9245541783/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-56961709/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (762703539/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4116032941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2375501629/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1126246113/5000000000) := imul_px (-2375501629/10000000000) (-1126246113/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (942510231/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (105755219/1000000000) := imul_nn (942510231/10000000000) (105755219/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (57634761/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1454495833/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4391547521/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (697551623/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp192 rp193 h1 h2
  have hx13r : (18039288831020392767/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7222640895678456637/204800000000000000) := imul_nn (18039288831020392767/512000000000000000) (7222640895678456637/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4002473/1048576) (4037975/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1963/512) (17751/1048576) (by norm_num) hx13
  have hc13r : (-3902641583/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7588041719/10000000000) := cos_encl2 _ (1963/512) (isub (-3902641583/5000000000) (-7588041719/10000000000) (imul_py (-769721391/1000000000) (-307844439/400000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-13508657/1250000000) (13508657/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6514103271/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6252581303/10000000000) := sin_encl2 _ (1963/512) (iadd (-6514103271/10000000000) (-6252581303/10000000000) (imul_py (-1276759931/2000000000) (-6382884919/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-1017997/78125000) (1017997/78125000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3902641583/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7588041719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6514103271/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6252581303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-959778801/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-358563711/2000000000) := imul_px (-959778801/5000000000) (-358563711/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1602017017/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1477290741/10000000000) := imul_px (-1602017017/10000000000) (-1477290741/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-844509279/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-169161361/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (348691313/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4103122243/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp194 rp195 h1 h2
  have hx14r : (232006127489718907/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9289151918082653021/256000000000000000) := imul_nn (232006127489718907/6400000000000000) (9289151918082653021/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5069893/1048576) (5106619/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (4969/1024) (18363/1048576) (by norm_num) hx14
  have hc14r : (1223296923/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1570323407/10000000000) := cos_encl2 _ (4969/1024) (isub (1223296923/10000000000) (1570323407/10000000000) (imul_nn (698351531/5000000000) (349229317/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-173406139/10000000000) (173406139/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9926413687/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9875968783/10000000000) := sin_encl2 _ (4969/1024) (iadd (-9926413687/10000000000) (-9875968783/10000000000) (imul_py (-4950975211/5000000000) (-618777003/625000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-4892653/2000000000) (4892653/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1223296923/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1570323407/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9926413687/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9875968783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (138613207/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (46356493/1250000000) := imul_nn (138613207/5000000000) (46356493/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-2344249469/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-447623037/2000000000) := imul_px (-2344249469/10000000000) (-447623037/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-88237009/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (16264611/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (89056207/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (932503529/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-3684951/2500000000) (159929579/2500000000) hM hS14 (by norm_num)
  have e2 := imul_nn (1529131601/2500000000) (64107341/25000000) hT hI14 (by norm_num)
  have e3 := icmul (970292449/2500000000) (324495451/625000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (2495739099/2500000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (7868645483/2500000000) := iadd (2495739099/2500000000) (7868645483/2500000000) (iadd (30508933/50000000) (6570663679/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-19411452629/10000000000) (11181523/250000000) hT hS14 (by norm_num)
  have f2 := imul_py (-211270331/2500000000) (-48702613/2500000000) hM hI14 (by norm_num)
  have f3 := icmul (-16409746283/5000000000) (-3133361259/1000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (12116970413/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (3411183481/1000000000) := isub (12116970413/10000000000) (3411183481/1000000000) (isub (-19216642177/10000000000) (323085561/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-10502643/625000000) (-30321639/2500000000) hM hr14 (by norm_num)
  have u2 := imul_px (-16116142773/5000000000) (-15371742281/5000000000) hT hi14 (by norm_num)
  have hY := iadd (-16200163917/5000000000) (-15432385559/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3808072987/10000000000) (101980663/200000000) hT hr14 (by norm_num)
  have v2 := imul_nx (979175393/10000000000) (1062238041/10000000000) hM hi14 (by norm_num)
  have hYI := isub (1372917473/5000000000) (4119857757/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-946519776583/5000000000) (-1889259681701/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12877807617/10000000000) (17186889649/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-70203739837/10000000000) (-52375268667/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-2014517847/5000000000) (-2882201677/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-74232775531/10000000000) (-6907183793/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (178503421/5000000000) (79672393/1250000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (211419039101/5000000000) (443775696731/10000000000) hw hi14 (by norm_num)
  have hZI := isub (-443418689889/10000000000) (-211100349529/5000000000) g3 g4 (by norm_num)
  have hPR2 : (4994696039/2000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (2959114521/625000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (741764457/1000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (15112908969/5000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4994696039/2000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (741764457/1000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (35/64) (9/16) (28159/2048) (1981077/8388608) (4994696039/2000000000) (741764457/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (28159/2048) ≤ t) (h4 : t ≤ (14093/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28159/2048) ≤ t ∧ t ≤ (14093/1024) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp170 rp171 h1 h2
  have hx2r : (9759165728680637613/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4884261607821916781/512000000000000000) := imul_nn (9759165728680637613/1024000000000000000) (4884261607821916781/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3404987/1048576) (3414853/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1665/512) (4933/1048576) (by norm_num) hx2
  have hc2r : (-2486086491/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9933873277/10000000000) := cos_encl2 _ (1665/512) (isub (-2486086491/2500000000) (-9933873277/10000000000) (imul_py (-1987832923/2000000000) (-4969527313/5000000000) pt42.1 hd2.1 (by norm_num)) (imul_nx (-5181349/10000000000) (5181349/10000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1148124421/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13182439/125000000) := sin_encl2 _ (1665/512) (iadd (-1148124421/10000000000) (-13182439/125000000) (imul_py (-220273173/2000000000) (-275338419/2500000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-11689639/2500000000) (11689639/2500000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2486086491/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9933873277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1148124421/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-13182439/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6806918237/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6726499767/10000000000) := imul_px (-6806918237/10000000000) (-6726499767/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-785892717/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-357047731/5000000000) := imul_px (-785892717/10000000000) (-357047731/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3193081763/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3273500233/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-785892717/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-357047731/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp172 rp173 h1 h2
  have hx3r : (15467911718289532651/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15482742984212202907/1024000000000000000) := imul_nn (15467911718289532651/1024000000000000000) (15482742984212202907/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2662345/1048576) (2677815/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5215/2048) (7735/1048576) (by norm_num) hx3
  have hc3r : (-2080422499/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4119372887/5000000000) := cos_encl2 _ (5215/2048) (isub (-2080422499/2500000000) (-4119372887/5000000000) (imul_py (-828033053/1000000000) (-207002631/250000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-20679733/5000000000) (20679733/5000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5545559051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2833937073/5000000000) := sin_encl2 _ (5215/2048) (iadd (5545559051/10000000000) (2833937073/5000000000) (imul_nn (1401660081/2500000000) (5606792873/10000000000) pt43.2 hd3.1 (by norm_num)) (imul_nx (-61081273/10000000000) (61081273/10000000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2080422499/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4119372887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5545559051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2833937073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4563373111/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-44409951/100000000) := imul_px (-4563373111/10000000000) (-44409951/100000000) hp3 hc3 (by norm_num)
  have hi3 : (2989265751/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (777024393/2500000000) := imul_nn (2989265751/10000000000) (777024393/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-342572837/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1167494867/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1101686517/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (239400211/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp174 rp175 h1 h2
  have hx4r : (19518331457374369161/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (976852321563757627/51200000000000000) := imul_nn (19518331457374369161/1024000000000000000) (976852321563757627/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (55269/262144) (60187/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (451/2048) (2459/262144) (by norm_num) hx4
  have hc4r : (1217198217/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1955799153/2000000000) := cos_encl2 _ (451/2048) (isub (1217198217/1250000000) (1955799153/2000000000) (imul_nn (1951615217/2000000000) (1219813177/1250000000) pt44.1 hd4.1 (by norm_num)) (imul_px (-20490349/10000000000) (20490349/10000000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1046379313/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2275930941/10000000000) := sin_encl2 _ (451/2048) (iadd (1046379313/5000000000) (2275930941/10000000000) (imul_nn (2184296731/10000000000) (546098209/2500000000) pt44.2 hd4.1 (by norm_num)) (imul_px (-18307621/2000000000) (18307621/2000000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1217198217/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1955799153/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1046379313/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2275930941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4464701321/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4581870619/10000000000) := imul_nn (4464701321/10000000000) (4581870619/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (479766877/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (42654773/400000000) := imul_nn (479766877/5000000000) (42654773/400000000) hp4 hs4 (by norm_num)
  have hS4 : (3094409973/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (426796969/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (790726697/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (692074287/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp176 rp177 h1 h2
  have hx5r : (45320162176205549553/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2268180849994631407/102400000000000000) := imul_nn (45320162176205549553/2048000000000000000) (2268180849994631407/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3438727/1048576) (3460985/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3369/1024) (11129/1048576) (by norm_num) hx5
  have hc5r : (-1238214747/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9873765999/10000000000) := cos_encl2 _ (3369/1024) (isub (-1238214747/1250000000) (-9873765999/10000000000) (imul_py (-1236252563/1250000000) (-9889463471/10000000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-245273/156250000) (245273/156250000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1583985223/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1373967611/10000000000) := sin_encl2 _ (3369/1024) (iadd (-1583985223/10000000000) (-1373967611/10000000000) (imul_py (-1479018069/10000000000) (-295786953/2000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-52483577/5000000000) (52483577/5000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1238214747/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9873765999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1583985223/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1373967611/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-410806097/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-998279211/2500000000) := imul_px (-410806097/1000000000) (-998279211/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-328452107/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-555655583/10000000000) := imul_px (-328452107/5000000000) (-555655583/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1013650997/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-144685273/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1253001287/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (726178963/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp178 rp179 h1 h2
  have hx6r : (50454154893966500239/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5050253239968704377/204800000000000000) := imul_nn (50454154893966500239/2048000000000000000) (5050253239968704377/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6066867/1048576) (6092109/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5937/1024) (12621/1048576) (by norm_num) hx6
  have hc6r : (4394201227/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1780268587/2000000000) := cos_encl2 _ (5937/1024) (isub (4394201227/5000000000) (1780268587/2000000000) (imul_nn (552784521/625000000) (8845193053/10000000000) pt46.1 hd6.1 (by norm_num)) (imul_nx (-28074941/5000000000) (28074941/5000000000) pt46.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4771499497/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1139558591/2500000000) := sin_encl2 _ (5937/1024) (iadd (-4771499497/10000000000) (-1139558591/2500000000) (imul_py (-4665035891/10000000000) (-466469797/1000000000) pt46.2 hd6.1 (by norm_num)) (imul_px (-53231803/5000000000) (53231803/5000000000) pt46.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4394201227/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1780268587/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4771499497/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1139558591/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3207743931/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3341213497/10000000000) := imul_nn (3207743931/10000000000) (3341213497/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1791032953/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1663743631/10000000000) := imul_px (-1791032953/10000000000) (-1663743631/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1097046467/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (552494481/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (714969621/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1240972221/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp180 rp181 h1 h2
  have hx7r : (54794883887222258261/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6855927932662270743/256000000000000000) := imul_nn (54794883887222258261/2048000000000000000) (6855927932662270743/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (850539/524288) (864149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3349/2048) (6805/524288) (by norm_num) hx7
  have hc7r : (-193413769/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514549751/10000000000) := cos_encl2 _ (3349/2048) (isub (-193413769/2500000000) (-514549751/10000000000) (imul_py (-644129543/10000000000) (-161018821/2500000000) pt47.1 hd7.1 (by norm_num)) (imul_px (-129525533/10000000000) (129525533/10000000000) pt47.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9970032219/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987593779/10000000000) := sin_encl2 _ (3349/2048) (iadd (9970032219/10000000000) (9987593779/10000000000) (imul_nn (77956193/78125000) (4989616647/5000000000) pt47.2 hd7.1 (by norm_num)) (imul_nx (-1672097/2000000000) (1672097/2000000000) pt47.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-193413769/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514549751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9970032219/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9987593779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-266922137/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-21526309/1250000000) := imul_px (-266922137/10000000000) (-21526309/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (834197253/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3445863609/10000000000) := imul_nn (834197253/2500000000) (3445863609/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1927170797/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2590261933/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4051758633/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (468683583/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp182 rp183 h1 h2
  have hx8r : (58554994372136173259/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29305569646906485611/1024000000000000000) := imul_nn (58554994372136173259/2048000000000000000) (29305569646906485611/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (453293/131072) (456915/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7111/2048) (1811/131072) (by norm_num) hx8
  have hc8r : (-4751702641/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4706403539/5000000000) := cos_encl2 _ (7111/2048) (isub (-4751702641/5000000000) (-4706403539/5000000000) (imul_py (-4729278801/5000000000) (-4728827379/5000000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-140149/31250000) (140149/31250000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3376559789/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3114875329/10000000000) := sin_encl2 _ (7111/2048) (iadd (-3376559789/10000000000) (-3114875329/10000000000) (imul_py (-3245872473/10000000000) (-649112529/2000000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-32671829/2500000000) (32671829/2500000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4751702641/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4706403539/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3376559789/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3114875329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1523954823/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-730585193/2500000000) := imul_px (-1523954823/5000000000) (-730585193/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1082922263/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-483528829/5000000000) := imul_px (-1082922263/10000000000) (-483528829/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1120738849/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-332078839/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (296883637/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (929944543/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp184 rp185 h1 h2
  have hx9r : (15467911718296065539/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30965485968411905323/1024000000000000000) := imul_nn (15467911718296065539/512000000000000000) (30965485968411905323/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2662111/524288) (2677537/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10429/2048) (7713/524288) (by norm_num) hx9
  have hc9r : (3571214169/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1922432773/5000000000) := cos_encl2 _ (10429/2048) (isub (3571214169/10000000000) (1922432773/5000000000) (imul_nn (1853919609/5000000000) (3708240497/10000000000) pt49.1 hd9.1 (by norm_num)) (imul_nx (-136625049/10000000000) (136625049/10000000000) pt49.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9341584747/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4615736551/5000000000) := sin_encl2 _ (10429/2048) (iadd (-9341584747/10000000000) (-4615736551/5000000000) (imul_py (-9287031411/10000000000) (-4643013219/5000000000) pt49.2 hd9.1 (by norm_num)) (imul_px (-6819167/1250000000) (6819167/1250000000) pt49.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3571214169/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1922432773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9341584747/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4615736551/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (518828987/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (578096063/5000000000) := imul_nn (518828987/5000000000) (578096063/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-702278571/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-335289037/1250000000) := imul_px (-702278571/2500000000) (-335289037/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (-664647/80000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (824113287/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (79861043/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (259366469/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp186 rp187 h1 h2
  have hx10r : (6483849363359298449/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16225165857788830617/512000000000000000) := imul_nn (6483849363359298449/204800000000000000) (16225165857788830617/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (127659/524288) (143701/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (265/1024) (8021/524288) (by norm_num) hx10
  have hc10r : (1925344637/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (970615707/1000000000) := cos_encl2 _ (265/1024) (isub (1925344637/2000000000) (970615707/1000000000) (imul_nn (386634979/400000000) (483350289/500000000) pt50.1 hd10.1 (by norm_num)) (imul_px (-3915129/1000000000) (3915129/1000000000) pt50.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (482181553/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2706995267/10000000000) := sin_encl2 _ (265/1024) (iadd (482181553/2000000000) (2706995267/10000000000) (imul_nn (2558801773/10000000000) (2559101259/10000000000) pt50.2 hd10.1 (by norm_num)) (imul_px (-18486751/1250000000) (18486751/1250000000) pt50.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1925344637/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (970615707/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (482181553/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2706995267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (659049797/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1377661539/5000000000) := imul_nn (659049797/2500000000) (1377661539/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (660207317/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (768444863/10000000000) := imul_nn (660207317/10000000000) (768444863/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2553118313/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (715887273/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (819929403/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1805910739/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp188 rp189 h1 h2
  have hx11r : (33761166493351472003/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33793538079560013459/1024000000000000000) := imul_nn (33761166493351472003/1024000000000000000) (33793538079560013459/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (407361/262144) (415679/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (3215/2048) (4159/262144) (by norm_num) hx11
  have hc11r : (-148933331/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (21046783/1250000000) := cos_encl2 _ (3215/2048) (isub (-148933331/10000000000) (21046783/1250000000) (imul_nn (4859927/5000000000) (9721079/10000000000) pt51.1 hd11.1 (by norm_num)) (imul_px (-31730637/2000000000) (31730637/2000000000) pt51.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9998582503/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000029901/2000000000) := sin_encl2 _ (3215/2048) (iadd (9998582503/10000000000) (2000029901/2000000000) (imul_nn (2499684183/2500000000) (2499998819/2500000000) pt51.2 hd11.1 (by norm_num)) (imul_px (-154229/10000000000) (154229/10000000000) pt51.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-148933331/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (21046783/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9998582503/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000029901/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-40131047/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (45369531/10000000000) := imul_px (-40131047/10000000000) (45369531/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (648776107/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2694604747/10000000000) := imul_nn (648776107/2500000000) (2694604747/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1256493633/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (453100737/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3415033831/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2250257743/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp190 rp191 h1 h2
  have hx12r : (69972486351353907017/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35019789415474869049/1024000000000000000) := imul_nn (69972486351353907017/2048000000000000000) (35019789415474869049/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2883699/1048576) (2918285/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2833/1024) (17293/1048576) (by norm_num) hx12
  have hc12r : (-4682756373/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9243439539/10000000000) := cos_encl2 _ (2833/1024) (isub (-4682756373/5000000000) (-9243439539/10000000000) (imul_py (-186102177/200000000) (-1860768687/2000000000) pt52.1 hd12.1 (by norm_num)) (imul_px (-7550487/1250000000) (7550487/1250000000) pt52.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (109646421/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (152644049/400000000) := sin_encl2 _ (2833/1024) (iadd (109646421/312500000) (152644049/400000000) (imul_nn (228884019/625000000) (3662642393/10000000000) pt52.2 hd12.1 (by norm_num)) (imul_nx (-9591177/625000000) (9591177/625000000) pt52.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4682756373/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9243439539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (109646421/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (152644049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2406326347/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-456902893/2000000000) := imul_px (-2406326347/10000000000) (-456902893/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (867171/10000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (122561161/1250000000) := imul_nn (867171/10000000) (122561161/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (106660919/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1340291431/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4282204831/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2740502387/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp192 rp193 h1 h2
  have hx13r : (72226408956733007241/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3614783129471802599/102400000000000000) := imul_nn (72226408956733007241/2048000000000000000) (3614783129471802599/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (504713/131072) (509175/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7921/2048) (2231/131072) (by norm_num) hx13
  have hc13r : (-1897704657/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7363712589/10000000000) := cos_encl2 _ (7921/2048) (isub (-1897704657/2500000000) (-7363712589/10000000000) (imul_py (-1869451807/2500000000) (-7476723989/10000000000) pt53.1 hd13.1 (by norm_num)) (imul_nx (-565057/50000000) (565057/50000000) pt53.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6766738837/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25434433/39062500) := sin_encl2 _ (7921/2048) (iadd (-6766738837/10000000000) (-25434433/39062500) (imul_py (-331972887/500000000) (-1327699189/2000000000) pt53.2 hd13.1 (by norm_num)) (imul_nx (-127281097/10000000000) (127281097/10000000000) pt53.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1897704657/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7363712589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6766738837/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-25434433/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1866814219/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-34796331/200000000) := imul_px (-1866814219/10000000000) (-34796331/200000000) hp13 hc13 (by norm_num)
  have hi13 : (-1664147821/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-769198907/5000000000) := imul_px (-1664147821/10000000000) (-769198907/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-17601533/100000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-399525119/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (261805701/1000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (49282587/125000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp194 rp195 h1 h2
  have hx14r : (928915191807620461/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4649029368285053767/128000000000000000) := imul_nn (928915191807620461/25600000000000000) (4649029368285053767/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5106347/1048576) (5142869/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10009/2048) (18261/1048576) (by norm_num) hx14
  have hc14r : (783764897/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1910785747/10000000000) := cos_encl2 _ (10009/2048) (isub (783764897/5000000000) (1910785747/10000000000) (imul_nn (347805179/2000000000) (869644823/5000000000) pt54.1 hd14.1 (by norm_num)) (imul_nx (-171496101/10000000000) (171496101/10000000000) pt54.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4938935913/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-613487431/625000000) := sin_encl2 _ (10009/2048) (iadd (-4938935913/5000000000) (-613487431/625000000) (imul_py (-1969516403/2000000000) (-9846088707/10000000000) pt54.2 hd14.1 (by norm_num)) (imul_px (-30289811/10000000000) (30289811/10000000000) pt54.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (783764897/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1910785747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4938935913/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-613487431/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (177618637/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (225628239/5000000000) := imul_nn (177618637/5000000000) (225628239/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-291598211/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-139029959/625000000) := imul_px (-291598211/1250000000) (-139029959/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-702458013/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (51731359/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (142635661/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1677859/9765625) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-23440773/10000000000) (25464103/400000000) hM hS14 (by norm_num)
  have e2 := imul_nn (490292673/1250000000) (23646066887/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (1243330459/2500000000) (1579397673/2500000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (8872222447/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (15300130077/5000000000) := iadd (8872222447/10000000000) (15300130077/5000000000) (iadd (3898900611/10000000000) (12141334731/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9667715603/5000000000) (711962933/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-48657911/625000000) (-124806203/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-2041187477/625000000) (-973209713/312500000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (11932085813/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (34149489141/10000000000) := isub (11932085813/10000000000) (34149489141/10000000000) (isub (-19210625003/10000000000) (1490489509/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-25559449/1250000000) (-155416307/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-16052709327/5000000000) (-3823188101/1250000000) hT hi14 (by norm_num)
  have hY := iadd (-16154947123/5000000000) (-6148184223/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (4884339061/10000000000) (1242101083/2000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (973209713/10000000000) (211408703/2000000000) hM hi14 (by norm_num)
  have hYI := isub (1913647773/5000000000) (2618647851/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1896666650773/10000000000) (-378576660633/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3222541809/2500000000) (17203369141/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-85588311277/10000000000) (-67242270461/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-1003294333/2500000000) (-114695643/400000000) hwi hi14 (by norm_num)
  have hZ := iadd (-89601488609/10000000000) (-2190926923/312500000) g1 g2 (by norm_num)
  have g3 := imul_nn (457906787/10000000000) (776313177/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (421067980849/10000000000) (55306460223/1250000000) hw hi14 (by norm_num)
  have hZI := isub (-441993774997/10000000000) (-52536458459/1250000000) g3 g4 (by norm_num)
  have hPR2 : (23709340809/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (5792235983/1250000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3341261317/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (29734105251/10000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (23709340809/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3341261317/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (35/64) (9/16) (14093/1024) (1981077/8388608) (23709340809/10000000000) (3341261317/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

end RB2_H_c16
end EM

#print axioms EM.RB2_H_c16.tile0
#print axioms EM.RB2_H_c16.tile1
#print axioms EM.RB2_H_c16.tile2
#print axioms EM.RB2_H_c16.tile3
#print axioms EM.RB2_H_c16.tile4
#print axioms EM.RB2_H_c16.tile5
#print axioms EM.RB2_H_c16.tile6
#print axioms EM.RB2_H_c16.tile7
#print axioms EM.RB2_H_c16.tile8
#print axioms EM.RB2_H_c16.tile9
