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
namespace RB2_H_c17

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

theorem pt0 : ((-124113761/125000000) ≤ Real.cos (3339/1024) ∧ Real.cos (3339/1024) ≤ (-9929100879/10000000000)) ∧ ((-1188678141/10000000000) ≤ Real.sin (3339/1024) ∧ Real.sin (3339/1024) ≤ (-59433907/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-835889081/1000000000) ≤ Real.cos (1311/512) ∧ Real.cos (1311/512) ≤ (-8358890809/10000000000)) ∧ ((1372245979/2500000000) ≤ Real.sin (1311/512) ∧ Real.sin (1311/512) ≤ (5488983917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9716297251/10000000000) ≤ Real.cos (489/2048) ∧ Real.cos (489/2048) ≤ (2429074313/2500000000)) ∧ ((2365072457/10000000000) ≤ Real.sin (489/2048) ∧ Real.sin (489/2048) ≤ (1182536229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-394271573/400000000) ≤ Real.cos (6781/2048) ∧ Real.cos (6781/2048) ≤ (-2464197331/2500000000)) ∧ ((-84316431/500000000) ≤ Real.sin (6781/2048) ∧ Real.sin (6781/2048) ≤ (-1686328619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((2238566367/2500000000) ≤ Real.cos (11923/2048) ∧ Real.cos (11923/2048) ≤ (8954265469/10000000000)) ∧ ((-4452092757/10000000000) ≤ Real.sin (11923/2048) ∧ Real.sin (11923/2048) ≤ (-1113023189/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 35 64 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 34 64 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-22553417/250000000) ≤ Real.cos (1701/1024) ∧ Real.cos (1701/1024) ≤ (-902136679/10000000000)) ∧ ((9959224337/10000000000) ≤ Real.sin (1701/1024) ∧ Real.sin (1701/1024) ≤ (4979612169/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 35 64 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 34 64 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4683139283/5000000000) ≤ Real.cos (7167/2048) ∧ Real.cos (7167/2048) ≤ (-1873255713/2000000000)) ∧ ((-3503259317/10000000000) ≤ Real.sin (7167/2048) ∧ Real.sin (7167/2048) ≤ (-875814829/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 35 64 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 34 64 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((994672821/2500000000) ≤ Real.cos (10489/2048) ∧ Real.cos (10489/2048) ≤ (795738257/2000000000)) ∧ ((-9174421817/10000000000) ≤ Real.sin (10489/2048) ∧ Real.sin (10489/2048) ≤ (-1146802727/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 35 64 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 34 64 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1917023069/2000000000) ≤ Real.cos (37/128) ∧ Real.cos (37/128) ≤ (4792557673/5000000000)) ∧ ((2850537459/10000000000) ≤ Real.sin (37/128) ∧ Real.sin (37/128) ≤ (142526873/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 35 64 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 34 64 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-153806599/5000000000) ≤ Real.cos (205/128) ∧ Real.cos (205/128) ≤ (-307613197/10000000000)) ∧ ((4997633793/5000000000) ≤ Real.sin (205/128) ∧ Real.sin (205/128) ≤ (9995267587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 35 64 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 34 64 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-588745703/625000000) ≤ Real.cos (5733/2048) ∧ Real.cos (5733/2048) ≤ (-9419931247/10000000000)) ∧ ((3356321691/10000000000) ≤ Real.sin (5733/2048) ∧ Real.sin (5733/2048) ≤ (839080423/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 35 64 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 34 64 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-906239151/1250000000) ≤ Real.cos (3995/1024) ∧ Real.cos (3995/1024) ≤ (-7249913207/10000000000)) ∧ ((-6887580017/10000000000) ≤ Real.sin (3995/1024) ∧ Real.sin (3995/1024) ≤ (-430473751/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 35 64 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 34 64 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((519892959/2500000000) ≤ Real.cos (315/64) ∧ Real.cos (315/64) ≤ (2079571837/10000000000)) ∧ ((-9781379299/10000000000) ≤ Real.sin (315/64) ∧ Real.sin (315/64) ≤ (-4890689649/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 35 64 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 34 64 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((1833351611/2000000000) ≤ Real.cos (6013/1024) ∧ Real.cos (6013/1024) ≤ (1145844757/1250000000)) ∧ ((-3996316649/10000000000) ≤ Real.sin (6013/1024) ∧ Real.sin (6013/1024) ≤ (-499539581/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 35 64 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 34 64 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((4440643227/5000000000) ≤ Real.cos (489/1024) ∧ Real.cos (489/1024) ≤ (1776257291/2000000000)) ∧ ((4595949403/10000000000) ≤ Real.sin (489/1024) ∧ Real.sin (489/1024) ≤ (1148987351/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 35 64 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 34 64 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-9917645971/10000000000) ≤ Real.cos (6697/2048) ∧ Real.cos (6697/2048) ≤ (-991764597/1000000000)) ∧ ((-1280741347/10000000000) ≤ Real.sin (6697/2048) ∧ Real.sin (6697/2048) ≤ (-640370673/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-527399761/625000000) ≤ Real.cos (2637/1024) ∧ Real.cos (2637/1024) ≤ (-337535847/400000000)) ∧ ((670744339/1250000000) ≤ Real.sin (2637/1024) ∧ Real.sin (2637/1024) ≤ (5365954713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((9671985583/10000000000) ≤ Real.cos (263/1024) ∧ Real.cos (263/1024) ≤ (604499099/625000000)) ∧ ((1270107759/5000000000) ≤ Real.sin (263/1024) ∧ Real.sin (263/1024) ≤ (2540215519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((-9818287643/10000000000) ≤ Real.cos (6825/2048) ∧ Real.cos (6825/2048) ≤ (-4909143821/5000000000)) ∧ ((-474422529/2500000000) ≤ Real.sin (6825/2048) ∧ Real.sin (6825/2048) ≤ (-379538023/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((905614259/1000000000) ≤ Real.cos (11971/2048) ∧ Real.cos (11971/2048) ≤ (9056142591/10000000000)) ∧ ((-2120511813/5000000000) ≤ Real.sin (11971/2048) ∧ Real.sin (11971/2048) ≤ (-33928189/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((-57734483/500000000) ≤ Real.cos (1727/1024) ∧ Real.cos (1727/1024) ≤ (-1154689659/10000000000)) ∧ ((9933110881/10000000000) ≤ Real.sin (1727/1024) ∧ Real.sin (1727/1024) ≤ (4966555441/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-4632580451/5000000000) ≤ Real.cos (903/256) ∧ Real.cos (903/256) ≤ (-9265160901/10000000000)) ∧ ((-1881275729/5000000000) ≤ Real.sin (903/256) ∧ Real.sin (903/256) ≤ (-3762551457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((1060326501/2500000000) ≤ Real.cos (2637/512) ∧ Real.cos (2637/512) ≤ (848261201/2000000000)) ∧ ((-4528005173/5000000000) ≤ Real.sin (2637/512) ∧ Real.sin (2637/512) ≤ (-1811202069/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((4747220503/5000000000) ≤ Real.cos (327/1024) ∧ Real.cos (327/1024) ≤ (9494441007/10000000000)) ∧ ((784840349/2500000000) ≤ Real.sin (327/1024) ∧ Real.sin (327/1024) ≤ (3139361397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-123952857/2000000000) ≤ Real.cos (209/128) ∧ Real.cos (209/128) ≤ (-154941071/2500000000)) ∧ ((9980776133/10000000000) ≤ Real.sin (209/128) ∧ Real.sin (209/128) ≤ (4990388067/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-238116819/250000000) ≤ Real.cos (725/256) ∧ Real.cos (725/256) ≤ (-9524672759/10000000000)) ∧ ((304640917/1000000000) ≤ Real.sin (725/256) ∧ Real.sin (725/256) ≤ (3046409171/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-7010309263/10000000000) ≤ Real.cos (2015/512) ∧ Real.cos (2015/512) ≤ (-3505154631/5000000000)) ∧ ((-7131308719/10000000000) ≤ Real.sin (2015/512) ∧ Real.sin (2015/512) ≤ (-3565654359/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((302761577/1250000000) ≤ Real.cos (1269/256) ∧ Real.cos (1269/256) ≤ (2422092617/10000000000)) ∧ ((-9702240327/10000000000) ≤ Real.sin (1269/256) ∧ Real.sin (1269/256) ≤ (-4851120163/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((9303352011/10000000000) ≤ Real.cos (12099/2048) ∧ Real.cos (12099/2048) ≤ (2325838003/2500000000)) ∧ ((-458387823/1250000000) ≤ Real.sin (12099/2048) ∧ Real.sin (12099/2048) ≤ (-3667102583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((2176765169/2500000000) ≤ Real.cos (1053/2048) ∧ Real.cos (1053/2048) ≤ (8707060677/10000000000)) ∧ ((983607531/2000000000) ≤ Real.sin (1053/2048) ∧ Real.sin (1053/2048) ≤ (614754707/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((2193878123/10000000000) ≤ Real.cos (691/512) ∧ Real.cos (691/512) ≤ (548469531/2500000000)) ∧ ((4878188669/5000000000) ≤ Real.sin (691/512) ∧ Real.sin (691/512) ≤ (9756377339/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (35/64) 35 64 (3563017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 34 64 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 36 64 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 35 64 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 36 64 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 35 64 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 36 64 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 35 64 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 36 64 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 35 64 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 36 64 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 35 64 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 36 64 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 35 64 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 36 64 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 35 64 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 36 64 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 35 64 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 36 64 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 35 64 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-1995193219/2000000000) ≤ Real.cos (411/128) ∧ Real.cos (411/128) ≤ (-4987983047/5000000000)) ∧ ((-692892833/10000000000) ≤ Real.sin (411/128) ∧ Real.sin (411/128) ≤ (-21652901/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 37 64 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 36 64 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-1974005903/2500000000) ≤ Real.cos (5081/2048) ∧ Real.cos (5081/2048) ≤ (-7896023611/10000000000)) ∧ ((6136188647/10000000000) ≤ Real.sin (5081/2048) ∧ Real.sin (5081/2048) ≤ (767023581/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 37 64 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 36 64 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((1980935659/2000000000) ≤ Real.cos (283/2048) ∧ Real.cos (283/2048) ≤ (1238084787/1250000000)) ∧ ((1377442509/10000000000) ≤ Real.sin (283/2048) ∧ Real.sin (283/2048) ≤ (137744251/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 37 64 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 36 64 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-1997218791/2000000000) ≤ Real.cos (3271/1024) ∧ Real.cos (3271/1024) ≤ (-4993046977/5000000000)) ∧ ((-527188333/10000000000) ≤ Real.sin (3271/1024) ∧ Real.sin (3271/1024) ≤ (-131797083/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 37 64 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 36 64 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((32430541/39062500) ≤ Real.cos (11657/2048) ∧ Real.cos (11657/2048) ≤ (8302218497/10000000000)) ∧ ((-2787165587/5000000000) ≤ Real.sin (11657/2048) ∧ Real.sin (11657/2048) ≤ (-5574331173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 37 64 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 36 64 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((126887447/2500000000) ≤ Real.cos (3113/2048) ∧ Real.cos (3113/2048) ≤ (507549789/10000000000)) ∧ ((4993555677/5000000000) ≤ Real.sin (3113/2048) ∧ Real.sin (3113/2048) ≤ (1997422271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 37 64 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 36 64 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-4892715741/5000000000) ≤ Real.cos (6859/2048) ∧ Real.cos (6859/2048) ≤ (-9785431481/10000000000)) ∧ ((-2060420037/10000000000) ≤ Real.sin (6859/2048) ∧ Real.sin (6859/2048) ≤ (-515105009/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 37 64 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 36 64 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((98777511/400000000) ≤ Real.cos (5081/1024) ∧ Real.cos (5081/1024) ≤ (154339861/625000000)) ∧ ((-9690298091/10000000000) ≤ Real.sin (5081/1024) ∧ Real.sin (5081/1024) ≤ (-969029809/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 37 64 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 36 64 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((4962793333/5000000000) ≤ Real.cos (125/1024) ∧ Real.cos (125/1024) ≤ (9925586667/10000000000)) ∧ ((1217673733/10000000000) ≤ Real.sin (125/1024) ∧ Real.sin (125/1024) ≤ (608836867/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 37 64 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 36 64 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((712872247/5000000000) ≤ Real.cos (731/512) ∧ Real.cos (731/512) ≤ (285148899/2000000000)) ∧ ((4948920403/5000000000) ≤ Real.sin (731/512) ∧ Real.sin (731/512) ≤ (9897840807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 37 64 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 36 64 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-4332991039/5000000000) ≤ Real.cos (1341/512) ∧ Real.cos (1341/512) ≤ (-8665982077/10000000000)) ∧ ((2495032797/5000000000) ≤ Real.sin (1341/512) ∧ Real.sin (1341/512) ≤ (998013119/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 37 64 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 36 64 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-8396120781/10000000000) ≤ Real.cos (3805/1024) ∧ Real.cos (3805/1024) ≤ (-419806039/500000000)) ∧ ((-5431864859/10000000000) ≤ Real.sin (3805/1024) ∧ Real.sin (3805/1024) ≤ (-2715932429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 37 64 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 36 64 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((90393923/5000000000) ≤ Real.cos (1211/256) ∧ Real.cos (1211/256) ≤ (180787847/10000000000)) ∧ ((-1999673131/2000000000) ≤ Real.sin (1211/256) ∧ Real.sin (1211/256) ≤ (-4999182827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 37 64 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 36 64 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 38 64 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 37 64 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 38 64 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 37 64 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 38 64 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 37 64 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 38 64 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 37 64 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 38 64 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 37 64 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 38 64 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 37 64 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 38 64 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 37 64 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 38 64 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 37 64 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 38 64 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 37 64 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 38 64 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 37 64 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 38 64 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 37 64 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 38 64 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 37 64 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((-2490455171/2500000000) ≤ Real.cos (6613/2048) ∧ Real.cos (6613/2048) ≤ (-9961820683/10000000000)) ∧ ((-87299981/1000000000) ≤ Real.sin (6613/2048) ∧ Real.sin (6613/2048) ≤ (-872999809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((-1614476137/2000000000) ≤ Real.cos (5141/2048) ∧ Real.cos (5141/2048) ≤ (-2018095171/2500000000)) ∧ ((5902259743/10000000000) ≤ Real.sin (5141/2048) ∧ Real.sin (5141/2048) ≤ (184445617/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((1230950657/1250000000) ≤ Real.cos (179/1024) ∧ Real.cos (179/1024) ≤ (9847605257/10000000000)) ∧ ((54348689/312500000) ≤ Real.sin (179/1024) ∧ Real.sin (179/1024) ≤ (1739158049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((-9954696433/10000000000) ≤ Real.cos (6629/2048) ∧ Real.cos (6629/2048) ≤ (-622168527/625000000)) ∧ ((-9507991/100000000) ≤ Real.sin (6629/2048) ∧ Real.sin (6629/2048) ≤ (-950799099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt160 : ((171136561/200000000) ≤ Real.cos (5877/1024) ∧ Real.cos (5877/1024) ≤ (8556828051/10000000000)) ∧ ((-64687583/125000000) ≤ Real.sin (5877/1024) ∧ Real.sin (5877/1024) ≤ (-5175006639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt161 : ((-4927357/10000000000) ≤ Real.cos (1609/1024) ∧ Real.cos (1609/1024) ≤ (-1231839/2500000000)) ∧ ((4999999393/5000000000) ≤ Real.sin (1609/1024) ∧ Real.sin (1609/1024) ≤ (9999998787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt162 : ((-9658179309/10000000000) ≤ Real.cos (6971/2048) ∧ Real.cos (6971/2048) ≤ (-2414544827/2500000000)) ∧ ((-1296106907/5000000000) ≤ Real.sin (6971/2048) ∧ Real.sin (6971/2048) ≤ (-2592213813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt163 : ((1514006381/5000000000) ≤ Real.cos (10281/2048) ∧ Real.cos (10281/2048) ≤ (3028012763/10000000000)) ∧ ((-595658573/625000000) ≤ Real.sin (10281/2048) ∧ Real.sin (10281/2048) ≤ (-9530537167/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((4916858849/5000000000) ≤ Real.cos (187/1024) ∧ Real.cos (187/1024) ≤ (9833717699/10000000000)) ∧ ((1816038607/10000000000) ≤ Real.sin (187/1024) ∧ Real.sin (187/1024) ≤ (113502413/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((399940643/5000000000) ≤ Real.cos (3053/2048) ∧ Real.cos (3053/2048) ≤ (799881287/10000000000)) ∧ ((4983979081/5000000000) ≤ Real.sin (3053/2048) ∧ Real.sin (3053/2048) ≤ (9967958163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-8973704493/10000000000) ≤ Real.cos (2749/1024) ∧ Real.cos (2749/1024) ≤ (-2243426123/2500000000)) ∧ ((110319501/250000000) ≤ Real.sin (2749/1024) ∧ Real.sin (2749/1024) ≤ (4412780041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((-100141619/125000000) ≤ Real.cos (1937/512) ∧ Real.cos (1937/512) ≤ (-8011329519/10000000000)) ∧ ((-5984864187/10000000000) ≤ Real.sin (1937/512) ∧ Real.sin (1937/512) ≤ (-2992432093/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((877908247/10000000000) ≤ Real.cos (9831/2048) ∧ Real.cos (9831/2048) ≤ (109738531/1250000000)) ∧ ((-9961389317/10000000000) ≤ Real.sin (9831/2048) ∧ Real.sin (9831/2048) ≤ (-2490347329/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((1719399249/2000000000) ≤ Real.cos (5885/1024) ∧ Real.cos (5885/1024) ≤ (4298498123/5000000000)) ∧ ((-5107999173/10000000000) ≤ Real.sin (5885/1024) ∧ Real.sin (5885/1024) ≤ (-1276999793/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp170 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 37 64 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 36 64 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt172 : ((9174869/9765625) ≤ Real.cos (179/512) ∧ Real.cos (179/512) ≤ (9395065857/10000000000)) ∧ ((856327097/2500000000) ≤ Real.sin (179/512) ∧ Real.sin (179/512) ≤ (3425308389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp173 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (37/64) 37 64 (3377441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((16:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1763489/8388608) :=
  rpow_hi 16 (by norm_num) (9/16) 36 64 (1763489/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 38 64 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 37 64 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 39 64 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 38 64 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 39 64 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 38 64 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 39 64 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 38 64 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 39 64 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 38 64 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 39 64 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 38 64 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 39 64 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 38 64 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 39 64 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 38 64 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 39 64 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 38 64 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 39 64 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 38 64 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 39 64 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 38 64 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 39 64 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 38 64 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 40 64 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 39 64 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 40 64 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 39 64 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 40 64 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 39 64 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 40 64 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 39 64 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 40 64 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 39 64 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 40 64 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 39 64 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 40 64 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 39 64 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 40 64 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 39 64 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 40 64 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 39 64 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 40 64 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 39 64 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (14093/1024) ≤ t) (h4 : t ≤ (28213/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14093/1024) ≤ t ∧ t ≤ (28213/2048) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4884261607809092151/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9777880702581404821/1024000000000000000) := imul_nn (4884261607809092151/512000000000000000) (9777880702581404821/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1707059/524288) (1712077/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3339/1024) (2509/524288) (by norm_num) hx2
  have hc2r : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4961649359/5000000000) := cos_encl2 _ (3339/1024) (isub (-1986957869/2000000000) (-4961649359/5000000000) (imul_py (-124113761/125000000) (-9928987183/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1137693/2000000000) (1137693/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1141148441/10000000000) := sin_encl2 _ (3339/1024) (iadd (-309048557/2500000000) (-1141148441/10000000000) (imul_py (-1188678141/10000000000) (-74291533/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-47516087/10000000000) (47516087/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4961649359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1141148441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1718607013/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-679250841/1000000000) := imul_px (-1718607013/2500000000) (-679250841/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-106923861/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-195279327/2500000000) := imul_px (-106923861/1250000000) (-195279327/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (781392987/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (320749159/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-106923861/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-195279327/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7741371492093269777/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30995148500218468787/2048000000000000000) := imul_nn (7741371492093269777/512000000000000000) (30995148500218468787/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2677131/1048576) (2692725/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1311/512) (7797/1048576) (by norm_num) hx3
  have hc3r : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4158922371/5000000000) := cos_encl2 _ (1311/512) (isub (-839970579/1000000000) (-4158922371/5000000000) (imul_py (-835889081/1000000000) (-4179329861/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2040749/500000000) (2040749/500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2775569473/5000000000) := sin_encl2 _ (1311/512) (iadd (5426677141/10000000000) (2775569473/5000000000) (imul_nn (548883217/1000000000) (5488983917/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-62155029/10000000000) (62155029/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4158922371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2775569473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2342952787/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-912252401/2000000000) := imul_px (-2342952787/5000000000) (-912252401/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2975830521/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (96774643/312500000) := imul_nn (2975830521/10000000000) (96774643/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-780166813/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-270754083/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2120439633/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (578917817/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9768523215624737547/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1955576140515028307/102400000000000000) := imul_nn (9768523215624737547/512000000000000000) (1955576140515028307/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (240741/1048576) (259995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (489/2048) (9627/1048576) (by norm_num) hx4
  have hc4r : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2434502759/2500000000) := cos_encl2 _ (489/2048) (isub (9694173967/10000000000) (2434502759/2500000000) (imul_nn (9715887751/10000000000) (2429074313/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2714223/1250000000) (2714223/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (613569501/2500000000) := sin_encl2 _ (489/2048) (iadd (2275767233/10000000000) (613569501/2500000000) (imul_nn (2364972779/10000000000) (1182536229/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-44602773/5000000000) (44602773/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2434502759/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (613569501/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4542125151/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (932515417/2000000000) := imul_nn (4542125151/10000000000) (932515417/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (533145971/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (587556347/5000000000) := imul_nn (533145971/5000000000) (587556347/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (119271661/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (330880667/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (127469263/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1745391981/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22681808499920622531/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4540707182352837287/204800000000000000) := imul_nn (22681808499920622531/1024000000000000000) (4540707182352837287/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3460511/1048576) (3483233/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6781/2048) (11361/1048576) (by norm_num) hx5
  have hc5r : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9837939921/10000000000) := cos_encl2 _ (6781/2048) (isub (-493753009/500000000) (-9837939921/10000000000) (imul_py (-394271573/400000000) (-1232026347/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-3654171/2000000000) (3654171/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1579434343/10000000000) := sin_encl2 _ (6781/2048) (iadd (-448280979/2500000000) (-1579434343/10000000000) (imul_py (-84316431/500000000) (-1686229639/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3337353/312500000) (3337353/312500000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9837939921/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1579434343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4199640037/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-815989877/2000000000) := imul_px (-4199640037/10000000000) (-815989877/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-762575099/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-327508209/5000000000) := imul_px (-762575099/10000000000) (-327508209/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-19028883/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-154228543/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (606039119/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (354470943/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25251266199817816253/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10110181981071245057/409600000000000000) := imul_nn (25251266199817816253/1024000000000000000) (10110181981071245057/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3046051/524288) (3058525/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11923/2048) (6237/524288) (by norm_num) hx6
  have hc6r : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9007228159/10000000000) := cos_encl2 _ (11923/2048) (isub (8900669183/10000000000) (9007228159/10000000000) (imul_nn (8953631873/10000000000) (8954265469/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-5296269/1000000000) (5296269/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4345256593/10000000000) := sin_encl2 _ (11923/2048) (iadd (-2279306947/5000000000) (-4345256593/10000000000) (imul_py (-4452092757/10000000000) (-445177773/1000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-106521137/10000000000) (106521137/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9007228159/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4345256593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (417619743/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3476950393/10000000000) := imul_nn (417619743/1250000000) (3476950393/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-219963263/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-815518431/5000000000) := imul_px (-219963263/1250000000) (-815518431/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (265388679/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1352903839/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (166112593/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (602365341/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27423711730623363247/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13724990758830670863/512000000000000000) := imul_nn (27423711730623363247/1024000000000000000) (13724990758830670863/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (54009/32768) (54855/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1701/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-386749263/5000000000) := cos_encl2 _ (1701/1024) (isub (-515349833/5000000000) (-386749263/5000000000) (imul_py (-22553417/250000000) (-112757689/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-64281493/5000000000) (64281493/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9970869963/10000000000) := sin_encl2 _ (1701/1024) (iadd (4973374453/5000000000) (9970869963/10000000000) (imul_nn (9958394531/10000000000) (4979612169/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-18633/16000000) (18633/16000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-386749263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9970869963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-366584379/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-133433947/5000000000) := imul_px (-366584379/10000000000) (-133433947/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (137270743/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (709259019/2000000000) := imul_nn (137270743/400000000) (709259019/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1756525053/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (304867473/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4096218947/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4751025777/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29305569646880751793/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58667284215438350851/2048000000000000000) := imul_nn (29305569646880751793/1024000000000000000) (58667284215438350851/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1827471/524288) (1842033/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7167/2048) (7281/524288) (by norm_num) hx8
  have hc8r : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9316724191/10000000000) := cos_encl2 _ (7167/2048) (isub (-9414929749/10000000000) (-9316724191/10000000000) (imul_py (-4683139283/5000000000) (-4682687687/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-48651183/10000000000) (48651183/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-843212047/2500000000) := sin_encl2 _ (7167/2048) (iadd (-29066661/80000000) (-843212047/2500000000) (imul_py (-3503259317/10000000000) (-437865187/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-32518327/2500000000) (32518327/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9316724191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-843212047/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-77981349/250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2988034951/10000000000) := imul_px (-77981349/250000000) (-2988034951/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1203756957/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1081730881/10000000000) := imul_px (-1203756957/10000000000) (-1081730881/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1362728907/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-549095167/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (289246199/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (229330931/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7741371492096539353/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61990297000411912643/2048000000000000000) := imul_nn (7741371492096539353/256000000000000000) (61990297000411912643/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5355065/1048576) (5385671/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10489/2048) (15303/1048576) (by norm_num) hx9
  have hc9r : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2056291757/5000000000) := cos_encl2 _ (10489/2048) (isub (76887507/200000000) (2056291757/5000000000) (imul_nn (3978267579/10000000000) (795738257/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-133892229/10000000000) (133892229/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9115379467/10000000000) := sin_encl2 _ (10489/2048) (iadd (-9232487149/10000000000) (-9115379467/10000000000) (imul_py (-9174421817/10000000000) (-9173444799/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14516333/2500000000) (14516333/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2056291757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9115379467/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (289010893/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (319973177/2500000000) := imul_nn (289010893/2500000000) (319973177/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-287327733/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-342636153/1250000000) := imul_px (-287327733/1000000000) (-342636153/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (-41337067/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (730797541/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (959233/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (116025709/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3245033171555189923/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32481416614333092897/1024000000000000000) := imul_nn (3245033171555189923/102400000000000000) (32481416614333092897/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (287149/1048576) (319059/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (37/128) (15955/1048576) (by norm_num) hx10
  have hc10r : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925697753/2000000000) := cos_encl2 _ (37/128) (isub (9540632339/10000000000) (1925697753/2000000000) (imul_nn (4792002879/5000000000) (4792557673/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-43373419/10000000000) (43373419/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (599276673/2000000000) := sin_encl2 _ (37/128) (iadd (2704361571/10000000000) (599276673/2000000000) (imul_nn (712551869/2500000000) (142526873/500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-29169181/2000000000) (29169181/2000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925697753/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (599276673/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (270833211/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (566680547/2000000000) := imul_nn (270833211/1000000000) (566680547/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (767696419/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (881754243/10000000000) := imul_nn (767696419/10000000000) (881754243/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (100065871/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (891050069/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (786881079/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (361991983/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16896769039767118681/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67651819331485607019/2048000000000000000) := imul_nn (16896769039767118681/512000000000000000) (67651819331485607019/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (12989/8192) (13251/8192) hx11r (by norm_num)
  have hd11 := dtrig _ (205/128) (131/8192) (by norm_num) hx11
  have hc11r : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18467179/1250000000) := cos_encl2 _ (205/128) (isub (-467449631/10000000000) (-18467179/1250000000) (imul_py (-153806599/5000000000) (-61514773/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-159836433/10000000000) (159836433/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000037339/2000000000) := sin_encl2 _ (205/128) (iadd (1248633811/1250000000) (2000037339/2000000000) (imul_nn (2498497399/2500000000) (9995267587/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-1229777/2500000000) (1229777/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-18467179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000037339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-16345763/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-39808759/10000000000) := imul_px (-16345763/1250000000) (-39808759/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2691616457/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2797489537/10000000000) := imul_nn (2691616457/10000000000) (2797489537/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2370880671/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3524391517/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (13587881/39062500) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1151862363/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35019789415449078859/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70106671310494038209/2048000000000000000) := imul_nn (35019789415449078859/1024000000000000000) (70106671310494038209/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (729489/262144) (738159/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5733/2048) (4335/262144) (by norm_num) hx12
  have hc12r : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4681570359/5000000000) := cos_encl2 _ (5733/2048) (isub (-592214611/625000000) (-4681570359/5000000000) (imul_py (-588745703/625000000) (-4709321623/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-867227/156250000) (867227/156250000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3512096389/10000000000) := sin_encl2 _ (5733/2048) (iadd (3200088079/10000000000) (3512096389/10000000000) (imul_nn (419482847/1250000000) (839080423/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-155774697/10000000000) (155774697/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4681570359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3512096389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2530954219/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2405714099/10000000000) := imul_px (-2530954219/10000000000) (-2405714099/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (164442621/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (234526339/2500000000) := imul_nn (164442621/2000000000) (234526339/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-40018387/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (559338709/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4300710641/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (693194351/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36147831294692221707/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7236491622208753759/204800000000000000) := imul_nn (36147831294692221707/1024000000000000000) (7236491622208753759/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2036451/524288) (2054429/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (3995/1024) (8989/524288) (by norm_num) hx13
  have hc13r : (-921000231/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7130758987/10000000000) := cos_encl2 _ (3995/1024) (isub (-921000231/1250000000) (-7130758987/10000000000) (imul_py (-906239151/1250000000) (-7248847627/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-369027/31250000) (369027/31250000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7011880917/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6762266791/10000000000) := sin_encl2 _ (3995/1024) (iadd (-7011880917/10000000000) (-6762266791/10000000000) (imul_py (-6887580017/10000000000) (-6886567691/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-1243009/100000000) (1243009/100000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-921000231/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7130758987/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7011880917/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6762266791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-377222521/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-438417343/2500000000) := imul_px (-377222521/2000000000) (-438417343/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-44873757/250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-207880749/1250000000) := imul_px (-44873757/250000000) (-207880749/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-2046186153/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-317495977/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2505760361/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (242656801/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (464902936828182647/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9306965555057562047/256000000000000000) := imul_nn (464902936828182647/12800000000000000) (9306965555057562047/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (642821/131072) (647419/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (315/64) (2299/131072) (by norm_num) hx14
  have hc14r : (1907686767/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (450227403/2000000000) := cos_encl2 _ (315/64) (isub (1907686767/10000000000) (450227403/2000000000) (imul_nn (415850389/2000000000) (2079571837/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-85782589/5000000000) (85782589/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-306807967/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2435849757/2500000000) := sin_encl2 _ (315/64) (iadd (-306807967/312500000) (-2435849757/2500000000) (imul_py (-9781379299/10000000000) (-9779874673/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-7295129/2000000000) (7295129/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1907686767/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (450227403/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-306807967/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2435849757/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (90104809/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (554015171/10000000000) := imul_nn (90104809/2000000000) (554015171/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-483243849/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1150512657/5000000000) := imul_px (-483243849/2000000000) (-1150512657/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-398915527/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-80976783/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (22385279/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (790741751/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (38164551484120212203/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (298446173139538567/8000000000000000) := imul_nn (38164551484120212203/1024000000000000000) (298446173139538567/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3069255/524288) (3088057/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6013/1024) (9401/524288) (by norm_num) hx15
  have hc15r : (4546813257/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2309603987/2500000000) := cos_encl2 _ (6013/1024) (isub (4546813257/5000000000) (2309603987/2500000000) (imul_nn (4582642203/5000000000) (1145844757/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-17914473/2500000000) (17914473/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2080342823/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1915652601/5000000000) := sin_encl2 _ (6013/1024) (iadd (-2080342823/5000000000) (-1915652601/5000000000) (imul_py (-3996316649/10000000000) (-3995674199/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-164368997/10000000000) (164368997/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4546813257/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2309603987/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2080342823/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1915652601/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (517013601/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (438358377/2000000000) := imul_nn (517013601/2500000000) (438358377/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-987112627/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-871307787/10000000000) := imul_px (-987112627/10000000000) (-871307787/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (59049037/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1055407551/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-897571511/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (142035143/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (19537046431256000153/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19555761405144047997/512000000000000000) := imul_nn (19537046431256000153/512000000000000000) (19555761405144047997/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (240741/524288) (259995/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (489/1024) (9627/524288) (by norm_num) hx16
  have hc16r : (8795398193/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8965677487/10000000000) := cos_encl2 _ (489/1024) (isub (8795398193/10000000000) (8965677487/10000000000) (imul_nn (355191569/400000000) (1776257291/2000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-10548879/1250000000) (10548879/1250000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2216048011/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4759027989/10000000000) := sin_encl2 _ (489/1024) (iadd (2216048011/5000000000) (4759027989/10000000000) (imul_nn (4595174607/10000000000) (1148987351/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-32615717/2000000000) (32615717/2000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (8795398193/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8965677487/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2216048011/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (4759027989/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1930865703/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1027695921/5000000000) := imul_nn (1930865703/10000000000) (1027695921/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (194596811/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (545506311/5000000000) := imul_nn (194596811/2000000000) (545506311/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2403257999/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (130193967/312500000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (1178321/156250000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1801188337/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-390581901/2000000000) (-27224407/250000000) hM hS16 (by norm_num)
  have e2 := imul_nn (207575973/2000000000) (12406476209/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (1930865703/625000000) (1027695921/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (3747352701/1250000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (5661024561/1000000000) := iadd (3747352701/1250000000) (5661024561/1000000000) (iadd (-22875741/250000000) (11861988069/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (33075307597/10000000000) (57393162359/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-844307033/10000000000) (-34171309/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (194596811/125000000) (545506311/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (7826638477/5000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (1333428891/312500000) := isub (7826638477/5000000000) (1333428891/312500000) (isub (16554739453/5000000000) (3639841837/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-481732463/5000000000) (-874923521/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (3347720773/2500000000) (7514828883/5000000000) hT hi16 (by norm_num)
  have hY := iadd (6213709083/5000000000) (2830946849/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (26573916359/10000000000) (28314829121/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-511412167/10000000000) (-440883399/10000000000) hM hi16 (by norm_num)
  have hYI := isub (13507399879/5000000000) (3603280161/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-5938474603/31250000) (-1896525049209/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (860168457/1000000000) (516595459/400000000) hT h2s (by norm_num)
  have g1 := imul_py (-195294276047/5000000000) (-366193517239/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (836930193/10000000000) (88064401/625000000) hwi hi16 (by norm_num)
  have hZ := iadd (-389751621901/10000000000) (-364784486823/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (415217443/2500000000) (2654515231/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-103663211957/5000000000) (-92264431639/5000000000) hw hi16 (by norm_num)
  have hZI := isub (3723794661/200000000) (41996187829/2000000000) g3 g4 (by norm_num)
  have hPR2 : (521787453/250000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (1939864693/400000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1104947251/5000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (15127987679/5000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (521787453/250000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1104947251/5000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (17/32) (35/64) (28213/2048) (961549/4194304) (521787453/250000000) (1104947251/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (28213/2048) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28213/2048) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9777880702555730991/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (9777880702555730991/1024000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (427999/131072) (429217/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6697/2048) (609/131072) (by norm_num) hx2
  have hc2r : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911588207/10000000000) := cos_encl2 _ (6697/2048) (isub (-4961798341/5000000000) (-9911588207/10000000000) (imul_py (-9917645971/10000000000) (-4958769459/5000000000) pt45.1 hd2.1 (by norm_num)) (imul_nx (-5950711/10000000000) (5950711/10000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1234647149/10000000000) := sin_encl2 _ (6697/2048) (iadd (-1326821719/10000000000) (-1234647149/10000000000) (imul_py (-1280741347/10000000000) (-1280727521/10000000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-11520093/2500000000) (11520093/2500000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9911588207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1234647149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6866683231/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6784492553/10000000000) := imul_px (-6866683231/10000000000) (-6784492553/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-459050521/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-105639659/1250000000) := imul_px (-459050521/5000000000) (-105639659/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3133316769/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3215507447/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-459050521/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-105639659/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15497574250083546457/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (15497574250083546457/1024000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (336583/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2637/1024) (953/131072) (by norm_num) hx3
  have hc3r : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4199579137/5000000000) := cos_encl2 _ (2637/1024) (isub (-847741103/1000000000) (-4199579137/5000000000) (imul_py (-527399761/625000000) (-1054771641/1250000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-19507427/5000000000) (19507427/5000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2713654357/5000000000) := sin_encl2 _ (2637/1024) (iadd (1326114719/2500000000) (2713654357/5000000000) (imul_nn (5365812877/10000000000) (5365954713/10000000000) pt46.2 hd3.1 (by norm_num)) (imul_nx (-61354001/10000000000) (61354001/10000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4199579137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2713654357/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2364627321/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-115146299/250000000) := imul_px (-2364627321/5000000000) (-115146299/250000000) hp3 hc3 (by norm_num)
  have hi3 : (2908809611/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3027707969/10000000000) := imul_nn (2908809611/10000000000) (3027707969/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1595937873/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1390344513/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1990708569/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2182590697/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19555761405124581027/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (19555761405124581027/1024000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (64887/262144) (69769/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (263/1024) (2441/262144) (by norm_num) hx4
  have hc4r : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (605977453/625000000) := cos_encl2 _ (263/1024) (isub (9647912603/10000000000) (605977453/625000000) (imul_nn (9671566267/10000000000) (604499099/625000000) pt47.1 hd4.1 (by norm_num)) (imul_px (-739177/312500000) (739177/312500000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (657569479/2500000000) := sin_encl2 _ (263/1024) (iadd (2450042993/10000000000) (657569479/2500000000) (imul_nn (254010539/1000000000) (2540215519/10000000000) pt47.2 hd4.1 (by norm_num)) (imul_px (-90062397/10000000000) (90062397/10000000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (605977453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (657569479/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4520449771/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2321144699/5000000000) := imul_nn (4520449771/10000000000) (2321144699/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (114794741/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1259381767/10000000000) := imul_nn (114794741/1000000000) (1259381767/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1462255949/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (650388977/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3138655979/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (215123279/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45407071823476940571/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (45407071823476940571/2048000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1741613/524288) (1752787/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6825/2048) (5587/524288) (by norm_num) hx5
  have hc5r : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898753853/5000000000) := cos_encl2 _ (6825/2048) (isub (-4919255053/5000000000) (-4898753853/5000000000) (imul_py (-9818287643/10000000000) (-9817730169/10000000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-20222463/10000000000) (20222463/10000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1792955189/10000000000) := sin_encl2 _ (6825/2048) (iadd (-2002317293/10000000000) (-1792955189/10000000000) (imul_py (-474422529/2500000000) (-948791183/5000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-104627177/10000000000) (104627177/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4898753853/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1792955189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1046024029/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2031590753/5000000000) := imul_px (-1046024029/2500000000) (-2031590753/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-851540317/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-743566893/10000000000) := imul_px (-851540317/10000000000) (-743566893/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-629792109/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-811236621/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1143557831/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2698405571/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50550909905304764773/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (50550909905304764773/2048000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (382291/65536) (383853/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (11971/2048) (781/65536) (by norm_num) hx6
  have hc6r : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1821336671/2000000000) := cos_encl2 _ (11971/2048) (isub (225123969/250000000) (1821336671/2000000000) (imul_nn (2263874881/2500000000) (9056142591/10000000000) pt49.1 hd6.1 (by norm_num)) (imul_nx (-12635191/2500000000) (12635191/2500000000) pt49.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1033199847/2500000000) := sin_encl2 _ (11971/2048) (iadd (-543618339/1250000000) (-1033199847/2500000000) (imul_py (-2120511813/5000000000) (-2120361237/5000000000) pt49.2 hd6.1 (by norm_num)) (imul_px (-53961543/5000000000) (53961543/5000000000) pt49.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1821336671/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1033199847/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (211256507/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3515341869/10000000000) := imul_nn (211256507/625000000) (3515341869/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-41969271/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1551288859/10000000000) := imul_px (-41969271/250000000) (-1551288859/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1060259947/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (84503289/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (304172411/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (143389589/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (54899963035271194727/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (54899963035271194727/2048000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (877399/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1727/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1025286017/10000000000) := cos_encl2 _ (1727/1024) (isub (-256799093/2000000000) (-1025286017/10000000000) (imul_py (-57734483/500000000) (-577295911/5000000000) pt50.1 hd7.1 (by norm_num)) (imul_px (-25861161/2000000000) (25861161/2000000000) pt50.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9948142233/10000000000) := sin_encl2 _ (1727/1024) (iadd (99172379/100000000) (9948142233/10000000000) (imul_nn (9932269251/10000000000) (4966555441/5000000000) pt50.2 hd7.1 (by norm_num)) (imul_nx (-15031351/10000000000) (15031351/10000000000) pt50.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1025286017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9948142233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-114168243/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-353738127/10000000000) := imul_px (-114168243/2500000000) (-353738127/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1710793431/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (442276453/1250000000) := imul_nn (1710793431/5000000000) (442276453/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (831923461/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2350367121/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1007482921/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (292833021/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58667284215386833913/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (58667284215386833913/2048000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3684057/1048576) (3713319/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (903/256) (14631/1048576) (by norm_num) hx8
  have hc8r : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9211759307/10000000000) := cos_encl2 _ (903/256) (isub (-9317660569/10000000000) (-9211759307/10000000000) (imul_py (-4632580451/5000000000) (-4632129487/5000000000) pt51.1 hd8.1 (by norm_num)) (imul_nx (-52499667/10000000000) (52499667/10000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3632906461/10000000000) := sin_encl2 _ (903/256) (iadd (-486478773/1250000000) (-3632906461/10000000000) (imul_py (-1881275729/5000000000) (-3762185187/10000000000) pt51.2 hd8.1 (by norm_num)) (imul_nx (-64639363/5000000000) (64639363/5000000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9211759307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3632906461/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1543513887/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2954370893/10000000000) := imul_px (-1543513887/5000000000) (-2954370893/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1289399607/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1165136077/10000000000) := imul_px (-1289399607/10000000000) (-1165136077/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-355795213/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-151000943/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2740532077/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3520192259/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15497574250090091873/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (15497574250090091873/512000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5385329/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2637/512) (15247/1048576) (by norm_num) hx9
  have hc9r : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1093246621/2500000000) := cos_encl2 _ (2637/512) (isub (64205893/156250000) (1093246621/2500000000) (imul_nn (4240857631/10000000000) (848261201/2000000000) pt52.1 hd9.1 (by norm_num)) (imul_nx (-131680479/10000000000) (131680479/10000000000) pt52.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4496690771/5000000000) := sin_encl2 _ (2637/512) (iadd (-9117681787/10000000000) (-4496690771/5000000000) (imul_py (-4528005173/5000000000) (-9055052983/10000000000) pt52.2 hd9.1 (by norm_num)) (imul_px (-61671441/10000000000) (61671441/10000000000) pt52.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1093246621/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4496690771/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1235672223/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (170116713/1250000000) := imul_nn (1235672223/10000000000) (170116713/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1418774159/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2704403181/10000000000) := imul_px (-1418774159/5000000000) (-2704403181/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-187508629/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (189232483/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-97016241/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (407894539/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6496283322861461243/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (6496283322861461243/204800000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159437/524288) (175411/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (327/1024) (7987/524288) (by norm_num) hx10
  have hc10r : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9542266019/10000000000) := cos_encl2 _ (327/1024) (isub (2361378571/2500000000) (9542266019/10000000000) (imul_nn (296666853/312500000) (9494441007/10000000000) pt53.1 hd10.1 (by norm_num)) (imul_px (-11956253/2500000000) (11956253/2500000000) pt53.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65679993/200000000) := sin_encl2 _ (327/1024) (iadd (149717943/500000000) (65679993/200000000) (imul_nn (3138997113/10000000000) (3139361397/10000000000) pt53.2 hd10.1 (by norm_num)) (imul_px (-144638253/10000000000) (144638253/10000000000) pt53.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9542266019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (65679993/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2681330621/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1404014861/5000000000) := imul_nn (2681330621/10000000000) (1404014861/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (425009473/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (30199747/312500000) := imul_nn (425009473/5000000000) (30199747/312500000) hp10 hs10 (by norm_num)
  have hS10 : (311727749/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1782479827/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (150600541/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (891090491/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33825909665717002721/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (846457031298139839/25600000000000000) := imul_nn (33825909665717002721/1024000000000000000) (846457031298139839/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1695355/1048576) (1728901/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (209/128) (16773/1048576) (by norm_num) hx11
  have hc11r : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92006541/2000000000) := cos_encl2 _ (209/128) (isub (-389708287/5000000000) (-92006541/2000000000) (imul_py (-123952857/2000000000) (-309842497/5000000000) pt54.1 hd11.1 (by norm_num)) (imul_px (-159652289/10000000000) (159652289/10000000000) pt54.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990689871/10000000000) := sin_encl2 _ (209/128) (iadd (4984792749/5000000000) (9990689871/10000000000) (imul_nn (1995899847/2000000000) (4990388067/5000000000) pt54.2 hd11.1 (by norm_num)) (imul_nx (-9913737/10000000000) (9913737/10000000000) pt54.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-92006541/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9990689871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-218036901/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-1549483/125000000) := imul_px (-218036901/10000000000) (-1549483/125000000) hp11 hc11 (by norm_num)
  have hi11 : (1343183053/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (139741643/500000000) := imul_nn (1343183053/5000000000) (139741643/500000000) hp11 hs11 (by norm_num)
  have hS11 : (2275785091/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1720500507/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3439368811/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2288506921/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70106671310442408419/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (877172047375479229/25600000000000000) := imul_nn (70106671310442408419/2048000000000000000) (877172047375479229/25600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (738053/262144) (746747/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (725/256) (4347/262144) (by norm_num) hx12
  have hc12r : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9472846169/10000000000) := cos_encl2 _ (725/256) (isub (-9575189807/10000000000) (-9472846169/10000000000) (imul_py (-238116819/250000000) (-595210201/625000000) pt55.1 hd12.1 (by norm_num)) (imul_px (-50517047/10000000000) (50517047/10000000000) pt55.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3204351953/10000000000) := sin_encl2 _ (725/256) (iadd (1444023769/5000000000) (3204351953/10000000000) (imul_nn (38074879/125000000) (3046409171/10000000000) pt55.2 hd12.1 (by norm_num)) (imul_nx (-78971391/5000000000) (78971391/5000000000) pt55.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9472846169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3204351953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-639399937/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2433901217/10000000000) := imul_px (-639399937/2500000000) (-2433901217/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (371019559/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (427952339/5000000000) := imul_nn (371019559/5000000000) (427952339/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-281814657/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1007099797/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4181407929/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (135822963/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72364916222035879587/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (90542712318423779/2560000000000000) := imul_nn (72364916222035879587/2048000000000000000) (90542712318423779/2560000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2054423/524288) (2072297/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2015/512) (8937/524288) (by norm_num) hx13
  have hc13r : (-1782967343/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1721932669/2500000000) := cos_encl2 _ (2015/512) (isub (-1782967343/2500000000) (-1721932669/2500000000) (imul_py (-7010309263/10000000000) (-1401858157/2000000000) pt56.1 hd13.1 (by norm_num)) (imul_nx (-121560109/10000000000) (121560109/10000000000) pt56.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3625403137/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7010775107/10000000000) := sin_encl2 _ (2015/512) (iadd (-3625403137/5000000000) (-7010775107/10000000000) (imul_py (-7131308719/10000000000) (-3565136331/5000000000) pt56.2 hd13.1 (by norm_num)) (imul_nx (-23899511/2000000000) (23899511/2000000000) pt56.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1782967343/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1721932669/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3625403137/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7010775107/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-456416441/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1693901357/10000000000) := imul_px (-456416441/2500000000) (-1693901357/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1856112063/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-862080853/5000000000) := imul_px (-1856112063/10000000000) (-862080853/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2107480421/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-17170039/250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1162647933/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1854378407/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (930696555505110127/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (116448404669312707/3200000000000000) := imul_nn (930696555505110127/25600000000000000) (116448404669312707/3200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1294835/262144) (1304077/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1269/256) (4621/262144) (by norm_num) hx14
  have hc14r : (2250687961/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (518624191/2000000000) := cos_encl2 _ (1269/256) (isub (2250687961/10000000000) (518624191/2000000000) (imul_nn (2421716299/10000000000) (2422092617/10000000000) pt57.1 hd14.1 (by norm_num)) (imul_nx (-85514169/5000000000) (85514169/5000000000) pt57.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-304529259/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1931607389/2000000000) := sin_encl2 _ (1269/256) (iadd (-304529259/312500000) (-1931607389/2000000000) (imul_py (-9702240327/10000000000) (-4850366453/5000000000) pt57.2 hd14.1 (by norm_num)) (imul_px (-42695961/10000000000) (42695961/10000000000) pt57.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2250687961/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (518624191/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-304529259/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1931607389/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (265764029/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (638178991/10000000000) := imul_nn (265764029/5000000000) (638178991/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2398273629/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-285108249/1250000000) := imul_px (-2398273629/10000000000) (-285108249/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-1575952363/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-48622569/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-72977763/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (713945411/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76402220323670158723/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3734147347614827/100000000000000) := imul_nn (76402220323670158723/2048000000000000000) (3734147347614827/100000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3087973/524288) (3106715/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12099/2048) (9371/524288) (by norm_num) hx15
  have hc15r : (4618160503/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368896939/10000000000) := cos_encl2 _ (12099/2048) (isub (4618160503/5000000000) (9368896939/10000000000) (imul_nn (9301865933/10000000000) (2325838003/2500000000) pt58.1 hd15.1 (by norm_num)) (imul_nx (-65544927/10000000000) (65544927/10000000000) pt58.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3833388503/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-218764431/625000000) := sin_encl2 _ (12099/2048) (iadd (-3833388503/10000000000) (-218764431/625000000) (imul_py (-458387823/1250000000) (-733303363/2000000000) pt58.2 hd15.1 (by norm_num)) (imul_px (-166285919/10000000000) (166285919/10000000000) pt58.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4618160503/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9368896939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3833388503/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-218764431/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2100505701/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (444549637/2000000000) := imul_nn (2100505701/10000000000) (444549637/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-90946217/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-796015529/10000000000) := imul_px (-90946217/1000000000) (-796015529/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (262276669/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (135882851/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-982439933/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (631875293/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39111522810262224673/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (244680954737739657/6400000000000000) := imul_nn (39111522810262224673/1024000000000000000) (244680954737739657/6400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (519811/1048576) (558461/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1053/2048) (19325/1048576) (by norm_num) hx16
  have hc16r : (4307471869/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (274928091/312500000) := cos_encl2 _ (1053/2048) (isub (4307471869/5000000000) (274928091/312500000) (imul_nn (8705581973/10000000000) (8707060677/10000000000) pt59.1 hd16.1 (by norm_num)) (imul_px (-18127647/2000000000) (18127647/2000000000) pt59.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1189183357/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2539253331/5000000000) := sin_encl2 _ (1053/2048) (iadd (1189183357/2500000000) (2539253331/5000000000) (imul_nn (2458601217/5000000000) (614754707/1250000000) pt59.2 hd16.1 (by norm_num)) (imul_px (-80234503/5000000000) (80234503/5000000000) pt59.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4307471869/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (274928091/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1189183357/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2539253331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1891250291/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2016882561/10000000000) := imul_nn (1891250291/10000000000) (2016882561/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (208850429/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (582126737/5000000000) := imul_nn (208850429/2000000000) (582126737/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2415803629/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4191008177/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (15453053/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1796128767/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp61 rp62 h1 h2
  have hx17r : (19983362018957875447/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (1000124310452160183/25600000000000000) := imul_nn (19983362018957875447/512000000000000000) (1000124310452160183/25600000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1395537/1048576) (1434799/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (691/512) (19631/1048576) (by norm_num) hx17
  have hc17r : (502709711/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (37133327/156250000) := cos_encl2 _ (691/512) (isub (502709711/2500000000) (37133327/156250000) (imul_nn (137093353/625000000) (548469531/2500000000) pt60.1 hd17.1 (by norm_num)) (imul_px (-45663701/2500000000) (45663701/2500000000) pt60.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4856797339/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1959490041/2000000000) := sin_encl2 _ (691/512) (iadd (4856797339/5000000000) (1959490041/2000000000) (imul_nn (1219333443/1250000000) (9756377339/10000000000) pt60.2 hd17.1 (by norm_num)) (imul_px (-20536433/5000000000) (20536433/5000000000) pt60.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (502709711/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (37133327/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4856797339/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1959490041/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (106761649/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (527555471/10000000000) := imul_nn (106761649/2500000000) (527555471/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2062899051/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2174890317/10000000000) := imul_nn (2062899051/10000000000) (2174890317/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (113714009/400000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (73727557/156250000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2124711263/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (992754771/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-221182671/1000000000) (-322041627/2500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (29269765069/10000000000) (27378315169/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (1814948033/2500000000) (8968443007/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (34317730491/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (62436906837/10000000000) := iadd (34317730491/10000000000) (62436906837/10000000000) (iadd (27057938359/10000000000) (5346846383/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (152979533/39062500) (65064569053/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-465353799/2500000000) (-962759791/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (35069283867/10000000000) (36973135389/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (63047697/200000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (15928350191/5000000000) := isub (63047697/200000000) (15928350191/5000000000) (isub (40125520239/10000000000) (66925984249/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-61822907/2500000000) (-12094093/625000000) hM hr17 (by norm_num)
  have u2 := imul_nn (14209123761/5000000000) (1874356157/625000000) hT hi17 (by norm_num)
  have hY := iadd (14085477947/5000000000) (116391379/39062500) u1 u2 (by norm_num)
  have v1 := imul_nn (5882942193/10000000000) (3637247681/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-1019479837/10000000000) (-233687783/2500000000) hM hi17 (by norm_num)
  have hYI := isub (272707733/400000000) (8293975199/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1903945922853/10000000000) (-950077811479/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2152481079/2500000000) (6463623047/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-100443708809/10000000000) (-16229099813/2000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (177614047/1000000000) (702883559/2500000000) hwi hi17 (by norm_num)
  have hZ := iadd (-98667568339/10000000000) (-78333964829/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (367683887/10000000000) (681983941/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-414087355171/10000000000) (-78396584627/2000000000) hw hi17 (by norm_num)
  have hZI := isub (196175303511/5000000000) (51846167389/1250000000) g3 g4 (by norm_num)
  have hPR2 : (4733992357/2500000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (47967438867/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (928684539/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (6096207351/2000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4733992357/2500000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (928684539/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (17/32) (35/64) (1765/128) (465537/2097152) (4733992357/2500000000) (928684539/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (14093/1024) ≤ t) (h4 : t ≤ (28213/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14093/1024) ≤ t ∧ t ≤ (28213/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp63 rp64 h1 h2
  have hx2r : (4884261607809092151/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9777880702581404821/1024000000000000000) := imul_nn (4884261607809092151/512000000000000000) (9777880702581404821/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1707059/524288) (1712077/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3339/1024) (2509/524288) (by norm_num) hx2
  have hc2r : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4961649359/5000000000) := cos_encl2 _ (3339/1024) (isub (-1986957869/2000000000) (-4961649359/5000000000) (imul_py (-124113761/125000000) (-9928987183/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-1137693/2000000000) (1137693/2000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1141148441/10000000000) := sin_encl2 _ (3339/1024) (iadd (-309048557/2500000000) (-1141148441/10000000000) (imul_py (-1188678141/10000000000) (-74291533/625000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-47516087/10000000000) (47516087/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4961649359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1141148441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3400188359/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3359669721/5000000000) := imul_px (-3400188359/5000000000) (-3359669721/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-423088309/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-6036743/78125000) := imul_px (-423088309/5000000000) (-6036743/78125000) hp2 hs2 (by norm_num)
  have hS2 : (1599811641/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1640330279/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-423088309/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-6036743/78125000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp65 rp66 h1 h2
  have hx3r : (7741371492093269777/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30995148500218468787/2048000000000000000) := imul_nn (7741371492093269777/512000000000000000) (30995148500218468787/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2677131/1048576) (2692725/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1311/512) (7797/1048576) (by norm_num) hx3
  have hc3r : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4158922371/5000000000) := cos_encl2 _ (1311/512) (isub (-839970579/1000000000) (-4158922371/5000000000) (imul_py (-835889081/1000000000) (-4179329861/5000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2040749/500000000) (2040749/500000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2775569473/5000000000) := sin_encl2 _ (1311/512) (iadd (5426677141/10000000000) (2775569473/5000000000) (imul_nn (548883217/1000000000) (5488983917/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-62155029/10000000000) (62155029/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4158922371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2775569473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2303077353/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4483632431/10000000000) := imul_px (-2303077353/5000000000) (-4483632431/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (365647989/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3044083379/10000000000) := imul_nn (365647989/1250000000) (3044083379/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-43954107/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1202971873/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1039503647/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (90855211/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp67 rp68 h1 h2
  have hx4r : (9768523215624737547/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1955576140515028307/102400000000000000) := imul_nn (9768523215624737547/512000000000000000) (1955576140515028307/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (240741/1048576) (259995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (489/2048) (9627/1048576) (by norm_num) hx4
  have hc4r : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2434502759/2500000000) := cos_encl2 _ (489/2048) (isub (9694173967/10000000000) (2434502759/2500000000) (imul_nn (9715887751/10000000000) (2429074313/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2714223/1250000000) (2714223/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (613569501/2500000000) := sin_encl2 _ (489/2048) (iadd (2275767233/10000000000) (613569501/2500000000) (imul_nn (2364972779/10000000000) (1182536229/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-44602773/5000000000) (44602773/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2434502759/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (613569501/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (277799809/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4562667551/10000000000) := imul_nn (277799809/625000000) (4562667551/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (130430443/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (574966211/5000000000) := imul_nn (130430443/1250000000) (574966211/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (37978319/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1679847839/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1561225419/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3421312697/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp69 rp70 h1 h2
  have hx5r : (22681808499920622531/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4540707182352837287/204800000000000000) := imul_nn (22681808499920622531/1024000000000000000) (4540707182352837287/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3460511/1048576) (3483233/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6781/2048) (11361/1048576) (by norm_num) hx5
  have hc5r : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9837939921/10000000000) := cos_encl2 _ (6781/2048) (isub (-493753009/500000000) (-9837939921/10000000000) (imul_py (-394271573/400000000) (-1232026347/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-3654171/2000000000) (3654171/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1579434343/10000000000) := sin_encl2 _ (6781/2048) (iadd (-448280979/2500000000) (-1579434343/10000000000) (imul_py (-84316431/500000000) (-1686229639/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-3337353/312500000) (3337353/312500000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9837939921/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1579434343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3999362/9765625) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-248664261/625000000) := imul_px (-3999362/9765625) (-248664261/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-371818701/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-319374891/5000000000) := imul_px (-371818701/5000000000) (-319374891/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-66067573/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-309466249/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (594703359/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (556512583/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp71 rp72 h1 h2
  have hx6r : (25251266199817816253/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10110181981071245057/409600000000000000) := imul_nn (25251266199817816253/1024000000000000000) (10110181981071245057/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3046051/524288) (3058525/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11923/2048) (6237/524288) (by norm_num) hx6
  have hc6r : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9007228159/10000000000) := cos_encl2 _ (11923/2048) (isub (8900669183/10000000000) (9007228159/10000000000) (imul_nn (8953631873/10000000000) (8954265469/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-5296269/1000000000) (5296269/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4345256593/10000000000) := sin_encl2 _ (11923/2048) (iadd (-2279306947/5000000000) (-4345256593/10000000000) (imul_py (-4452092757/10000000000) (-445177773/1000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-106521137/10000000000) (106521137/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9007228159/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4345256593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3248720993/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (42261983/125000000) := imul_nn (3248720993/10000000000) (42261983/125000000) hp6 hc6 (by norm_num)
  have hi6 : (-427781021/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1586007301/10000000000) := imul_px (-427781021/2500000000) (-1586007301/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (87665593/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1381013071/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (83461169/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (598277807/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp73 rp74 h1 h2
  have hx7r : (27423711730623363247/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13724990758830670863/512000000000000000) := imul_nn (27423711730623363247/1024000000000000000) (13724990758830670863/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (54009/32768) (54855/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1701/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-386749263/5000000000) := cos_encl2 _ (1701/1024) (isub (-515349833/5000000000) (-386749263/5000000000) (imul_py (-22553417/250000000) (-112757689/1250000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-64281493/5000000000) (64281493/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9970869963/10000000000) := sin_encl2 _ (1701/1024) (iadd (4973374453/5000000000) (9970869963/10000000000) (imul_nn (9958394531/10000000000) (4979612169/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-18633/16000000) (18633/16000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-386749263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9970869963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-17780311/500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-64718983/2500000000) := imul_px (-17780311/500000000) (-64718983/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3328996509/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (860023413/2500000000) := imul_nn (3328996509/10000000000) (860023413/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (367206721/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (250315021/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3996685861/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2318324633/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp75 rp76 h1 h2
  have hx8r : (29305569646880751793/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58667284215438350851/2048000000000000000) := imul_nn (29305569646880751793/1024000000000000000) (58667284215438350851/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1827471/524288) (1842033/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7167/2048) (7281/524288) (by norm_num) hx8
  have hc8r : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9316724191/10000000000) := cos_encl2 _ (7167/2048) (isub (-9414929749/10000000000) (-9316724191/10000000000) (imul_py (-4683139283/5000000000) (-4682687687/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-48651183/10000000000) (48651183/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-843212047/2500000000) := sin_encl2 _ (7167/2048) (iadd (-29066661/80000000) (-843212047/2500000000) (imul_py (-3503259317/10000000000) (-437865187/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-32518327/2500000000) (32518327/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9316724191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-843212047/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1509766991/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-11298869/39062500) := imul_px (-1509766991/5000000000) (-11298869/39062500) hp8 hc8 (by norm_num)
  have hi8 : (-1165273839/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1047149027/10000000000) := imul_px (-1165273839/10000000000) (-1047149027/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1183500377/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-194680127/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1415706011/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3589500239/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp77 rp78 h1 h2
  have hx9r : (7741371492096539353/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61990297000411912643/2048000000000000000) := imul_nn (7741371492096539353/256000000000000000) (61990297000411912643/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5355065/1048576) (5385671/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10489/2048) (15303/1048576) (by norm_num) hx9
  have hc9r : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2056291757/5000000000) := cos_encl2 _ (10489/2048) (isub (76887507/200000000) (2056291757/5000000000) (imul_nn (3978267579/10000000000) (795738257/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-133892229/10000000000) (133892229/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9115379467/10000000000) := sin_encl2 _ (10489/2048) (iadd (-9232487149/10000000000) (-9115379467/10000000000) (imul_py (-9174421817/10000000000) (-9173444799/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-14516333/2500000000) (14516333/2500000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2056291757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9115379467/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (69814259/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (618348889/5000000000) := imul_nn (69814259/625000000) (618348889/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-173519217/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-529715987/2000000000) := imul_px (-173519217/625000000) (-529715987/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-66472233/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (211834381/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1102091/200000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (58807519/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (3245033171555189923/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32481416614333092897/1024000000000000000) := imul_nn (3245033171555189923/102400000000000000) (32481416614333092897/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (287149/1048576) (319059/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (37/128) (15955/1048576) (by norm_num) hx10
  have hc10r : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925697753/2000000000) := cos_encl2 _ (37/128) (isub (9540632339/10000000000) (1925697753/2000000000) (imul_nn (4792002879/5000000000) (4792557673/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-43373419/10000000000) (43373419/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (599276673/2000000000) := sin_encl2 _ (37/128) (iadd (2704361571/10000000000) (599276673/2000000000) (imul_nn (712551869/2500000000) (142526873/500000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-29169181/2000000000) (29169181/2000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925697753/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (599276673/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (653155979/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2733275087/10000000000) := imul_nn (653155979/2500000000) (2733275087/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (148113447/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (850594543/10000000000) := imul_nn (148113447/2000000000) (850594543/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2546151683/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3580612611/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (159134357/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1791514847/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp81 rp82 h1 h2
  have hx11r : (16896769039767118681/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67651819331485607019/2048000000000000000) := imul_nn (16896769039767118681/512000000000000000) (67651819331485607019/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (12989/8192) (13251/8192) hx11r (by norm_num)
  have hd11 := dtrig _ (205/128) (131/8192) (by norm_num) hx11
  have hc11r : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18467179/1250000000) := cos_encl2 _ (205/128) (isub (-467449631/10000000000) (-18467179/1250000000) (imul_py (-153806599/5000000000) (-61514773/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-159836433/10000000000) (159836433/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000037339/2000000000) := sin_encl2 _ (205/128) (iadd (1248633811/1250000000) (2000037339/2000000000) (imul_nn (2498497399/2500000000) (9995267587/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-1229777/2500000000) (1229777/2500000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-18467179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000037339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-125957317/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-38344841/10000000000) := imul_px (-125957317/10000000000) (-38344841/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2592635611/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (168413423/625000000) := imul_nn (2592635611/10000000000) (168413423/625000000) hp11 hs11 (by norm_num)
  have hS11 : (1210097183/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (354226777/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (847076849/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (897225923/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp83 rp84 h1 h2
  have hx12r : (35019789415449078859/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70106671310494038209/2048000000000000000) := imul_nn (35019789415449078859/1024000000000000000) (70106671310494038209/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (729489/262144) (738159/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5733/2048) (4335/262144) (by norm_num) hx12
  have hc12r : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4681570359/5000000000) := cos_encl2 _ (5733/2048) (isub (-592214611/625000000) (-4681570359/5000000000) (imul_py (-588745703/625000000) (-4709321623/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-867227/156250000) (867227/156250000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3512096389/10000000000) := sin_encl2 _ (5733/2048) (iadd (3200088079/10000000000) (3512096389/10000000000) (imul_nn (419482847/1250000000) (839080423/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-155774697/10000000000) (155774697/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4681570359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3512096389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2434568887/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-231409859/1000000000) := imul_px (-2434568887/10000000000) (-231409859/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (790901209/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (45118993/500000000) := imul_nn (790901209/10000000000) (45118993/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-14374521/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (61408459/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (835841721/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (215540379/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp85 rp86 h1 h2
  have hx13r : (36147831294692221707/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7236491622208753759/204800000000000000) := imul_nn (36147831294692221707/1024000000000000000) (7236491622208753759/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2036451/524288) (2054429/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (3995/1024) (8989/524288) (by norm_num) hx13
  have hc13r : (-921000231/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7130758987/10000000000) := cos_encl2 _ (3995/1024) (isub (-921000231/1250000000) (-7130758987/10000000000) (imul_py (-906239151/1250000000) (-7248847627/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-369027/31250000) (369027/31250000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7011880917/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6762266791/10000000000) := sin_encl2 _ (3995/1024) (iadd (-7011880917/10000000000) (-6762266791/10000000000) (imul_py (-6887580017/10000000000) (-6886567691/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-1243009/100000000) (1243009/100000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-921000231/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7130758987/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7011880917/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6762266791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-906008383/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-33695537/200000000) := imul_px (-906008383/5000000000) (-33695537/200000000) hp13 hc13 (by norm_num)
  have hi13 : (-431108937/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-159771359/1000000000) := imul_px (-431108937/2500000000) (-159771359/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1826391287/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-45660767/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2454772857/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (758159177/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp87 rp88 h1 h2
  have hx14r : (464902936828182647/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9306965555057562047/256000000000000000) := imul_nn (464902936828182647/12800000000000000) (9306965555057562047/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (642821/131072) (647419/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (315/64) (2299/131072) (by norm_num) hx14
  have hc14r : (1907686767/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (450227403/2000000000) := cos_encl2 _ (315/64) (isub (1907686767/10000000000) (450227403/2000000000) (imul_nn (415850389/2000000000) (2079571837/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-85782589/5000000000) (85782589/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-306807967/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2435849757/2500000000) := sin_encl2 _ (315/64) (iadd (-306807967/312500000) (-2435849757/2500000000) (imul_py (-9781379299/10000000000) (-9779874673/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-7295129/2000000000) (7295129/2000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1907686767/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (450227403/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-306807967/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2435849757/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (108081111/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (26581739/500000000) := imul_nn (108081111/2500000000) (26581739/500000000) hp14 hc14 (by norm_num)
  have hi14 : (-463722387/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2208071917/10000000000) := imul_px (-463722387/2000000000) (-2208071917/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1394066843/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (7502711/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (68080461/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (12365031/78125000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp89 rp90 h1 h2
  have hx15r : (38164551484120212203/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (298446173139538567/8000000000000000) := imul_nn (38164551484120212203/1024000000000000000) (298446173139538567/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3069255/524288) (3088057/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6013/1024) (9401/524288) (by norm_num) hx15
  have hc15r : (4546813257/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2309603987/2500000000) := cos_encl2 _ (6013/1024) (isub (4546813257/5000000000) (2309603987/2500000000) (imul_nn (4582642203/5000000000) (1145844757/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-17914473/2500000000) (17914473/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2080342823/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1915652601/5000000000) := sin_encl2 _ (6013/1024) (iadd (-2080342823/5000000000) (-1915652601/5000000000) (imul_py (-3996316649/10000000000) (-3995674199/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-164368997/10000000000) (164368997/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4546813257/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2309603987/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2080342823/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1915652601/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (991186837/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1050492441/5000000000) := imul_nn (991186837/5000000000) (1050492441/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-946216071/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-167041797/2000000000) := imul_px (-946216071/10000000000) (-167041797/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (588306831/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (272001499/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-810055149/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (747514983/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-493002717/5000000000) (-128692119/5000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-11159221641/10000000000) (10297675887/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (2973560511/1000000000) (3151477323/1000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (3518075607/2000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (41555064879/10000000000) := iadd (3518075607/2000000000) (41555064879/10000000000) (iadd (-485809083/400000000) (10040291649/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1619337533/2000000000) (29976477701/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-338717727/10000000000) (4588203/125000000) hM hI15 (by norm_num)
  have f3 := icmul (-2838648213/2000000000) (-501125391/400000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (101288831/50000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (44508436493/10000000000) := isub (101288831/50000000) (44508436493/10000000000) (isub (309185257/400000000) (7578798857/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-38080351/400000000) (-433644241/5000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-6517479007/5000000000) (-5747363391/5000000000) hT hi15 (by norm_num)
  have hY := iadd (-13986966789/10000000000) (-386312977/312500000) u1 u2 (by norm_num)
  have v1 := imul_nn (2728280487/1000000000) (28942913319/10000000000) hT hr15 (by norm_num)
  have v2 := imul_nx (36540393/1000000000) (214377079/5000000000) hM hi15 (by norm_num)
  have hYI := isub (3356756339/1250000000) (28577509389/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-950148612261/5000000000) (-474127600193/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (2580505371/2000000000) (17219848633/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-399249574003/10000000000) (-75191845819/2000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-203671219/1250000000) (-215526127/2000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-80175788751/2000000000) (-37703685973/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (639440739/2500000000) (723572833/2000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (158398252687/10000000000) (22476147169/1250000000) hw hi15 (by norm_num)
  have hZI := isub (-44312853599/2500000000) (-77390194261/5000000000) g3 g4 (by norm_num)
  have hPR2 : (21544280423/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (23226949527/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (199371257/400000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (3022152009/1000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21544280423/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (199371257/400000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (35/64) (9/16) (28213/2048) (1907723/8388608) (21544280423/10000000000) (199371257/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (28213/2048) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28213/2048) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp63 rp64 h1 h2
  have hx2r : (9777880702555730991/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (9777880702555730991/1024000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (427999/131072) (429217/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6697/2048) (609/131072) (by norm_num) hx2
  have hc2r : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911588207/10000000000) := cos_encl2 _ (6697/2048) (isub (-4961798341/5000000000) (-9911588207/10000000000) (imul_py (-9917645971/10000000000) (-4958769459/5000000000) pt45.1 hd2.1 (by norm_num)) (imul_nx (-5950711/10000000000) (5950711/10000000000) pt45.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1234647149/10000000000) := sin_encl2 _ (6697/2048) (iadd (-1326821719/10000000000) (-1234647149/10000000000) (imul_py (-1280741347/10000000000) (-1280727521/10000000000) pt45.2 hd2.1 (by norm_num)) (imul_nx (-11520093/2500000000) (11520093/2500000000) pt45.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9911588207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1234647149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-271708613/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6711409931/10000000000) := imul_px (-271708613/400000000) (-6711409931/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-454105629/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-41800683/500000000) := imul_px (-454105629/5000000000) (-41800683/500000000) hp2 hs2 (by norm_num)
  have hS2 : (128291387/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3288590069/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-454105629/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-41800683/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp65 rp66 h1 h2
  have hx3r : (15497574250083546457/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (15497574250083546457/1024000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (336583/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2637/1024) (953/131072) (by norm_num) hx3
  have hc3r : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4199579137/5000000000) := cos_encl2 _ (2637/1024) (isub (-847741103/1000000000) (-4199579137/5000000000) (imul_py (-527399761/625000000) (-1054771641/1250000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-19507427/5000000000) (19507427/5000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2713654357/5000000000) := sin_encl2 _ (2637/1024) (iadd (1326114719/2500000000) (2713654357/5000000000) (imul_nn (5365812877/10000000000) (5365954713/10000000000) pt46.2 hd3.1 (by norm_num)) (imul_nx (-61354001/10000000000) (61354001/10000000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4199579137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2713654357/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4648766003/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-565932937/1250000000) := imul_px (-4648766003/10000000000) (-565932937/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (714825913/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (744044619/2500000000) := imul_nn (714825913/2500000000) (744044619/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-90092583/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1238873427/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (975546197/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (133760301/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp67 rp68 h1 h2
  have hx4r : (19555761405124581027/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (19555761405124581027/1024000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (64887/262144) (69769/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (263/1024) (2441/262144) (by norm_num) hx4
  have hc4r : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (605977453/625000000) := cos_encl2 _ (263/1024) (isub (9647912603/10000000000) (605977453/625000000) (imul_nn (9671566267/10000000000) (604499099/625000000) pt47.1 hd4.1 (by norm_num)) (imul_px (-739177/312500000) (739177/312500000) pt47.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (657569479/2500000000) := sin_encl2 _ (263/1024) (iadd (2450042993/10000000000) (657569479/2500000000) (imul_nn (254010539/1000000000) (2540215519/10000000000) pt47.2 hd4.1 (by norm_num)) (imul_px (-90062397/10000000000) (90062397/10000000000) pt47.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (605977453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (657569479/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2211793011/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4542814587/10000000000) := imul_nn (2211793011/5000000000) (4542814587/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1123349307/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1232395779/10000000000) := imul_nn (1123349307/10000000000) (1232395779/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1491052347/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (82598529/250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3074441701/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (674512119/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp69 rp70 h1 h2
  have hx5r : (45407071823476940571/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (45407071823476940571/2048000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1741613/524288) (1752787/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6825/2048) (5587/524288) (by norm_num) hx5
  have hc5r : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898753853/5000000000) := cos_encl2 _ (6825/2048) (isub (-4919255053/5000000000) (-4898753853/5000000000) (imul_py (-9818287643/10000000000) (-9817730169/10000000000) pt48.1 hd5.1 (by norm_num)) (imul_nx (-20222463/10000000000) (20222463/10000000000) pt48.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1792955189/10000000000) := sin_encl2 _ (6825/2048) (iadd (-2002317293/10000000000) (-1792955189/10000000000) (imul_py (-474422529/2500000000) (-948791183/5000000000) pt48.2 hd5.1 (by norm_num)) (imul_nx (-104627177/10000000000) (104627177/10000000000) pt48.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4898753853/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1792955189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4080188783/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3962276709/10000000000) := imul_px (-4080188783/10000000000) (-3962276709/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-207598317/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-725101199/10000000000) := imul_px (-207598317/2500000000) (-725101199/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1098084089/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-658335549/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2244048433/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (661864849/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp71 rp72 h1 h2
  have hx6r : (50550909905304764773/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (50550909905304764773/2048000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (382291/65536) (383853/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (11971/2048) (781/65536) (by norm_num) hx6
  have hc6r : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1821336671/2000000000) := cos_encl2 _ (11971/2048) (isub (225123969/250000000) (1821336671/2000000000) (imul_nn (2263874881/2500000000) (9056142591/10000000000) pt49.1 hd6.1 (by norm_num)) (imul_nx (-12635191/2500000000) (12635191/2500000000) pt49.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1033199847/2500000000) := sin_encl2 _ (11971/2048) (iadd (-543618339/1250000000) (-1033199847/2500000000) (imul_py (-2120511813/5000000000) (-2120361237/5000000000) pt49.2 hd6.1 (by norm_num)) (imul_px (-53961543/5000000000) (53961543/5000000000) pt49.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1821336671/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1033199847/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (205424151/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1709145101/5000000000) := imul_nn (205424151/625000000) (1709145101/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1632423283/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1508460977/10000000000) := imul_px (-1632423283/10000000000) (-1508460977/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2188702327/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2759954653/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (12232503/200000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1138998419/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp73 rp74 h1 h2
  have hx7r : (54899963035271194727/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (54899963035271194727/2048000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (877399/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1727/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1025286017/10000000000) := cos_encl2 _ (1727/1024) (isub (-256799093/2000000000) (-1025286017/10000000000) (imul_py (-57734483/500000000) (-577295911/5000000000) pt50.1 hd7.1 (by norm_num)) (imul_px (-25861161/2000000000) (25861161/2000000000) pt50.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9948142233/10000000000) := sin_encl2 _ (1727/1024) (iadd (99172379/100000000) (9948142233/10000000000) (imul_nn (9932269251/10000000000) (4966555441/5000000000) pt50.2 hd7.1 (by norm_num)) (imul_nx (-15031351/10000000000) (15031351/10000000000) pt50.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1025286017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9948142233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-442996917/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-343144639/10000000000) := imul_px (-442996917/10000000000) (-343144639/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3319119711/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1716126129/5000000000) := imul_nn (3319119711/10000000000) (1716126129/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (174570541/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1208405007/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3930744861/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4571250677/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp75 rp76 h1 h2
  have hx8r : (58667284215386833913/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (58667284215386833913/2048000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3684057/1048576) (3713319/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (903/256) (14631/1048576) (by norm_num) hx8
  have hc8r : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9211759307/10000000000) := cos_encl2 _ (903/256) (isub (-9317660569/10000000000) (-9211759307/10000000000) (imul_py (-4632580451/5000000000) (-4632129487/5000000000) pt51.1 hd8.1 (by norm_num)) (imul_nx (-52499667/10000000000) (52499667/10000000000) pt51.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3632906461/10000000000) := sin_encl2 _ (903/256) (iadd (-486478773/1250000000) (-3632906461/10000000000) (imul_py (-1881275729/5000000000) (-3762185187/10000000000) pt51.2 hd8.1 (by norm_num)) (imul_nx (-64639363/5000000000) (64639363/5000000000) pt51.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9211759307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3632906461/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2988338041/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-714980653/2500000000) := imul_px (-2988338041/10000000000) (-714980653/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-312044641/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1127887843/10000000000) := imul_px (-312044641/2500000000) (-1127887843/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1242632631/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-221556299/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2682566297/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1721681417/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp77 rp78 h1 h2
  have hx9r : (15497574250090091873/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (15497574250090091873/512000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5385329/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2637/512) (15247/1048576) (by norm_num) hx9
  have hc9r : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1093246621/2500000000) := cos_encl2 _ (2637/512) (isub (64205893/156250000) (1093246621/2500000000) (imul_nn (4240857631/10000000000) (848261201/2000000000) pt52.1 hd9.1 (by norm_num)) (imul_nx (-131680479/10000000000) (131680479/10000000000) pt52.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4496690771/5000000000) := sin_encl2 _ (2637/512) (iadd (-9117681787/10000000000) (-4496690771/5000000000) (imul_py (-4528005173/5000000000) (-9055052983/10000000000) pt52.2 hd9.1 (by norm_num)) (imul_px (-61671441/10000000000) (61671441/10000000000) pt52.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1093246621/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4496690771/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (5969847/50000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1315003731/10000000000) := imul_nn (5969847/50000000) (1315003731/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2741784273/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2613132013/10000000000) := imul_px (-2741784273/10000000000) (-2613132013/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-48663231/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (871891133/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-7402247/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (830230821/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (6496283322861461243/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (6496283322861461243/204800000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159437/524288) (175411/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (327/1024) (7987/524288) (by norm_num) hx10
  have hc10r : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9542266019/10000000000) := cos_encl2 _ (327/1024) (isub (2361378571/2500000000) (9542266019/10000000000) (imul_nn (296666853/312500000) (9494441007/10000000000) pt53.1 hd10.1 (by norm_num)) (imul_px (-11956253/2500000000) (11956253/2500000000) pt53.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65679993/200000000) := sin_encl2 _ (327/1024) (iadd (149717943/500000000) (65679993/200000000) (imul_nn (3138997113/10000000000) (3139361397/10000000000) pt53.2 hd10.1 (by norm_num)) (imul_px (-144638253/10000000000) (144638253/10000000000) pt53.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9542266019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (65679993/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2586576617/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2708798713/10000000000) := imul_nn (2586576617/10000000000) (2708798713/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (409990307/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (932241253/10000000000) := imul_nn (409990307/5000000000) (932241253/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1268956693/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1790344923/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (380381319/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (881236037/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp81 rp82 h1 h2
  have hx11r : (33825909665717002721/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (846457031298139839/25600000000000000) := imul_nn (33825909665717002721/1024000000000000000) (846457031298139839/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1695355/1048576) (1728901/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (209/128) (16773/1048576) (by norm_num) hx11
  have hc11r : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92006541/2000000000) := cos_encl2 _ (209/128) (isub (-389708287/5000000000) (-92006541/2000000000) (imul_py (-123952857/2000000000) (-309842497/5000000000) pt54.1 hd11.1 (by norm_num)) (imul_px (-159652289/10000000000) (159652289/10000000000) pt54.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990689871/10000000000) := sin_encl2 _ (209/128) (iadd (4984792749/5000000000) (9990689871/10000000000) (imul_nn (1995899847/2000000000) (4990388067/5000000000) pt54.2 hd11.1 (by norm_num)) (imul_nx (-9913737/10000000000) (9913737/10000000000) pt54.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-92006541/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9990689871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-210018821/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-23880043/2000000000) := imul_px (-210018821/10000000000) (-23880043/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (517515667/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (673013947/2500000000) := imul_nn (517515667/2000000000) (673013947/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (465578913/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3461289631/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3348340973/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2227263931/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp83 rp84 h1 h2
  have hx12r : (70106671310442408419/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (877172047375479229/25600000000000000) := imul_nn (70106671310442408419/2048000000000000000) (877172047375479229/25600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (738053/262144) (746747/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (725/256) (4347/262144) (by norm_num) hx12
  have hc12r : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9472846169/10000000000) := cos_encl2 _ (725/256) (isub (-9575189807/10000000000) (-9472846169/10000000000) (imul_py (-238116819/250000000) (-595210201/625000000) pt55.1 hd12.1 (by norm_num)) (imul_px (-50517047/10000000000) (50517047/10000000000) pt55.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3204351953/10000000000) := sin_encl2 _ (725/256) (iadd (1444023769/5000000000) (3204351953/10000000000) (imul_nn (38074879/125000000) (3046409171/10000000000) pt55.2 hd12.1 (by norm_num)) (imul_nx (-78971391/5000000000) (78971391/5000000000) pt55.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9472846169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3204351953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-492039937/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2341212273/10000000000) := imul_px (-492039937/2000000000) (-2341212273/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (713780443/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (411654799/5000000000) := imul_nn (713780443/10000000000) (411654799/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-826907/62500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (560038679/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (507765177/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (263891873/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp85 rp86 h1 h2
  have hx13r : (72364916222035879587/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (90542712318423779/2560000000000000) := imul_nn (72364916222035879587/2048000000000000000) (90542712318423779/2560000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2054423/524288) (2072297/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2015/512) (8937/524288) (by norm_num) hx13
  have hc13r : (-1782967343/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1721932669/2500000000) := cos_encl2 _ (2015/512) (isub (-1782967343/2500000000) (-1721932669/2500000000) (imul_py (-7010309263/10000000000) (-1401858157/2000000000) pt56.1 hd13.1 (by norm_num)) (imul_nx (-121560109/10000000000) (121560109/10000000000) pt56.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3625403137/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7010775107/10000000000) := sin_encl2 _ (2015/512) (iadd (-3625403137/5000000000) (-7010775107/10000000000) (imul_py (-7131308719/10000000000) (-3565136331/5000000000) pt56.2 hd13.1 (by norm_num)) (imul_nx (-23899511/2000000000) (23899511/2000000000) pt56.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1782967343/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1721932669/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3625403137/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7010775107/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-70157783/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1627356809/10000000000) := imul_px (-70157783/400000000) (-1627356809/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1783194793/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-828214193/5000000000) := imul_px (-1783194793/10000000000) (-828214193/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-377249939/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-507279451/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2278926623/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1810704537/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp87 rp88 h1 h2
  have hx14r : (930696555505110127/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (116448404669312707/3200000000000000) := imul_nn (930696555505110127/25600000000000000) (116448404669312707/3200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1294835/262144) (1304077/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1269/256) (4621/262144) (by norm_num) hx14
  have hc14r : (2250687961/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (518624191/2000000000) := cos_encl2 _ (1269/256) (isub (2250687961/10000000000) (518624191/2000000000) (imul_nn (2421716299/10000000000) (2422092617/10000000000) pt57.1 hd14.1 (by norm_num)) (imul_nx (-85514169/5000000000) (85514169/5000000000) pt57.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-304529259/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1931607389/2000000000) := sin_encl2 _ (1269/256) (iadd (-304529259/312500000) (-1931607389/2000000000) (imul_py (-9702240327/10000000000) (-4850366453/5000000000) pt57.2 hd14.1 (by norm_num)) (imul_px (-42695961/10000000000) (42695961/10000000000) pt57.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2250687961/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (518624191/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-304529259/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1931607389/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (510056179/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (612398659/10000000000) := imul_nn (510056179/10000000000) (612398659/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1150695631/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2188726961/10000000000) := imul_px (-1150695631/5000000000) (-2188726961/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-344048379/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (13139901/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-22464639/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1432682113/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp89 rp90 h1 h2
  have hx15r : (76402220323670158723/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3734147347614827/100000000000000) := imul_nn (76402220323670158723/2048000000000000000) (3734147347614827/100000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3087973/524288) (3106715/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12099/2048) (9371/524288) (by norm_num) hx15
  have hc15r : (4618160503/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368896939/10000000000) := cos_encl2 _ (12099/2048) (isub (4618160503/5000000000) (9368896939/10000000000) (imul_nn (9301865933/10000000000) (2325838003/2500000000) pt58.1 hd15.1 (by norm_num)) (imul_nx (-65544927/10000000000) (65544927/10000000000) pt58.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3833388503/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-218764431/625000000) := sin_encl2 _ (12099/2048) (iadd (-3833388503/10000000000) (-218764431/625000000) (imul_py (-458387823/1250000000) (-733303363/2000000000) pt58.2 hd15.1 (by norm_num)) (imul_px (-166285919/10000000000) (166285919/10000000000) pt58.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4618160503/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9368896939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3833388503/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-218764431/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1006740247/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (266332331/1250000000) := imul_nn (1006740247/5000000000) (266332331/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-87178271/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-76303613/1000000000) := imul_px (-87178271/1000000000) (-76303613/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (318643489/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (34934029/156250000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-894247349/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (669645983/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp91 rp92 h1 h2
  have hx16r : (39111522810262224673/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (244680954737739657/6400000000000000) := imul_nn (39111522810262224673/1024000000000000000) (244680954737739657/6400000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (519811/1048576) (558461/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1053/2048) (19325/1048576) (by norm_num) hx16
  have hc16r : (4307471869/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (274928091/312500000) := cos_encl2 _ (1053/2048) (isub (4307471869/5000000000) (274928091/312500000) (imul_nn (8705581973/10000000000) (8707060677/10000000000) pt59.1 hd16.1 (by norm_num)) (imul_px (-18127647/2000000000) (18127647/2000000000) pt59.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1189183357/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2539253331/5000000000) := sin_encl2 _ (1053/2048) (iadd (1189183357/2500000000) (2539253331/5000000000) (imul_nn (2458601217/5000000000) (614754707/1250000000) pt59.2 hd16.1 (by norm_num)) (imul_px (-80234503/5000000000) (80234503/5000000000) pt59.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4307471869/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (274928091/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1189183357/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (2539253331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (905533849/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (965686703/5000000000) := imul_nn (905533849/5000000000) (965686703/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (499989699/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (44595719/400000000) := imul_nn (499989699/5000000000) (44595719/400000000) hp16 hs16 (by norm_num)
  have hS16 : (612088669/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2083575631/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (105732049/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (892269479/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-59007513/312500000) (-107115517/1000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (1456551903/10000000000) (12303559613/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (905533849/312500000) (965686703/312500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (5709078931/2000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (6804742319/1250000000) := iadd (5709078931/2000000000) (6804742319/1250000000) (iadd (-431688513/10000000000) (2941995507/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1054007423/312500000) (57461109199/10000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-50538701/625000000) (-46257771/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (499989699/312500000) (44595719/25000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (15936207707/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (42270058047/10000000000) := isub (15936207707/10000000000) (42270058047/10000000000) (isub (33774495307/10000000000) (11653945683/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-35006143/400000000) (-792342117/10000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (2755119019/2000000000) (7686664457/5000000000) hT hi16 (by norm_num)
  have hY := iadd (161255519/125000000) (14580986797/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12474524649/5000000000) (26631828607/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-12629647/250000000) (-218745493/5000000000) hM hi16 (by norm_num)
  have hYI := isub (6346635071/2500000000) (27137014487/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-380786254883/2000000000) (-1900140974521/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6457443237/5000000000) (1765/1024) hT h2s (by norm_num)
  have g1 := imul_py (-183860111513/5000000000) (-17206419703/500000000) hw hr16 (by norm_num)
  have g2 := imul_nn (32286551/250000000) (384333223/2000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-183214380493/5000000000) (-68441345589/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2338973371/10000000000) (208061161/625000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-212267960273/10000000000) (-190010182781/10000000000) hw hi16 (by norm_num)
  have hZI := isub (24043644519/1250000000) (215596938849/10000000000) g3 g4 (by norm_num)
  have hPR2 : (30954269/16000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (11551347771/2500000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (421189873/1250000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (30699688629/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (30954269/16000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (421189873/1250000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (35/64) (9/16) (1765/128) (1841565/8388608) (30954269/16000000) (421189873/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (14039/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (14039/1024) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4865546633946774263/512000000000000000) := imul_nn (1214047286749113021/128000000000000000) (4865546633946774263/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3357077/1048576) (3376747/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (411/128) (9835/1048576) (by norm_num) hx2
  have hc2r : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246128547/1250000000) := cos_encl2 _ (411/128) (isub (-1996493001/2000000000) (-1246128547/1250000000) (imul_py (-1995193219/2000000000) (-4987763643/5000000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-649891/1000000000) (649891/1000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-149823477/2500000000) := sin_encl2 _ (411/128) (iadd (-786461279/10000000000) (-149823477/2500000000) (imul_py (-692892833/10000000000) (-346431177/5000000000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-46784223/5000000000) (46784223/5000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1246128547/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-149823477/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-844925693/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-667759017/1000000000) := imul_px (-844925693/1250000000) (-667759017/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-532534873/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-100356799/2500000000) := imul_px (-532534873/10000000000) (-100356799/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (405074307/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (332240983/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-532534873/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-100356799/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15423417920624076961/1024000000000000000) := imul_nn (1924219423600562267/128000000000000000) (15423417920624076961/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2586155/1048576) (2616789/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5081/2048) (15317/1048576) (by norm_num) hx3
  have hc3r : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1951386813/2500000000) := cos_encl2 _ (5081/2048) (isub (-1996414389/2500000000) (-1951386813/2500000000) (imul_py (-1974005903/2500000000) (-1973795299/2500000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-11204243/1250000000) (11204243/1250000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6251529257/10000000000) := sin_encl2 _ (5081/2048) (iadd (6020193377/10000000000) (6251529257/10000000000) (imul_nn (3067766993/5000000000) (767023581/1250000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-115340609/10000000000) (115340609/10000000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1951386813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6251529257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2152286687/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-20679379/50000000) := imul_px (-2152286687/5000000000) (-20679379/50000000) hp3 hc3 (by norm_num)
  have hi3 : (3189881669/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (421226527/1250000000) := imul_nn (3189881669/10000000000) (421226527/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-531989459/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-81346597/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (664336699/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (148419251/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (973109326788731521/51200000000000000) := imul_nn (2428094573499854937/128000000000000000) (973109326788731521/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31425/262144) (41023/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (283/2048) (4799/262144) (by norm_num) hx4
  have hc4r : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (620618423/625000000) := cos_encl2 _ (283/2048) (isub (9877802113/10000000000) (620618423/625000000) (imul_nn (1980603717/2000000000) (1238084787/1250000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-3152059/1250000000) (3152059/1250000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1558764803/10000000000) := sin_encl2 _ (283/2048) (iadd (5979447/50000000) (1558764803/10000000000) (imul_nn (1377211693/10000000000) (137744251/1000000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-181322293/10000000000) (181322293/10000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (620618423/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1558764803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4431943829/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4552878333/10000000000) := imul_nn (4431943829/10000000000) (4552878333/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (268284107/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (714697051/10000000000) := imul_nn (268284107/5000000000) (714697051/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3367964911/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3739412363/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (319391501/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3683082071/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2259489885267482461/102400000000000000) := imul_nn (5637861007253384001/256000000000000000) (2259489885267482461/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3327019/1048576) (3371989/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3271/1024) (22485/1048576) (by norm_num) hx5
  have hc5r : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246561671/1250000000) := cos_encl2 _ (3271/1024) (isub (-1249674831/1250000000) (-1246561671/1250000000) (imul_py (-1997218791/2000000000) (-9983798061/10000000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-11304693/10000000000) (11304693/10000000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889557/156250000) := sin_encl2 _ (3271/1024) (iadd (-741323811/10000000000) (-4889557/156250000) (imul_py (-527188333/10000000000) (-263533563/5000000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-107067739/5000000000) (107067739/5000000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1246561671/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4889557/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-808623789/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3932888067/10000000000) := imul_px (-808623789/2000000000) (-3932888067/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-11992161/400000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-123411979/10000000000) := imul_px (-11992161/400000000) (-123411979/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-337577017/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-24184463/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (578822197/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (889917523/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5030902237701031771/204800000000000000) := imul_nn (6276533420702604863/256000000000000000) (5030902237701031771/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2971743/524288) (2996641/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11657/2048) (12449/524288) (by norm_num) hx6
  have hc6r : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8434578667/10000000000) := cos_encl2 _ (11657/2048) (isub (2041879477/2500000000) (8434578667/10000000000) (imul_nn (4149939039/5000000000) (8302218497/10000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-13236017/1000000000) (13236017/1000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343906759/2500000000) := sin_encl2 _ (11657/2048) (iadd (-1442865973/2500000000) (-1343906759/2500000000) (imul_py (-2787165587/5000000000) (-2786379877/5000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-98566359/5000000000) (98566359/5000000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8434578667/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1343906759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (362352449/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (384825211/1250000000) := imul_nn (362352449/1250000000) (384825211/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-26332137/125000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-190792027/1000000000) := imul_px (-26332137/125000000) (-190792027/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1111832779/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (90160187/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (31501601/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (825874911/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6829658145650011989/256000000000000000) := imul_nn (6816523252137489637/256000000000000000) (6829658145650011989/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1566887/1048576) (1620825/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3113/2048) (26969/1048576) (by norm_num) hx7
  have hc7r : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30576589/400000000) := cos_encl2 _ (3113/2048) (isub (250516979/10000000000) (30576589/400000000) (imul_nn (101476383/2000000000) (507549789/10000000000) pt108.1 hd7.1 (by norm_num)) (imul_px (-32108117/1250000000) (32108117/1250000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000033071/2000000000) := sin_encl2 _ (3113/2048) (iadd (2492688529/2500000000) (2000033071/2000000000) (imul_nn (2495952029/2500000000) (1997422271/2000000000) pt108.2 hd7.1 (by norm_num)) (imul_px (-6527/5000000) (6527/5000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (30576589/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2000033071/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (20333151/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (255835977/10000000000) := imul_nn (20333151/2500000000) (255835977/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1618547777/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (209179813/625000000) := imul_nn (1618547777/5000000000) (209179813/625000000) hp7 hs7 (by norm_num)
  have hS7 : (1152499081/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3140961961/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4024635579/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (499862683/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29193279803655726353/1024000000000000000) := imul_nn (7284283720501190203/256000000000000000) (29193279803655726353/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482833/1048576) (3540783/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6859/2048) (28975/1048576) (by norm_num) hx8
  have hc8r : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1215595071/1250000000) := cos_encl2 _ (6859/2048) (isub (-9842366479/10000000000) (-1215595071/1250000000) (imul_py (-4892715741/5000000000) (-1956339113/2000000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-56934997/10000000000) (56934997/10000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-894617689/5000000000) := sin_encl2 _ (6859/2048) (iadd (-116540903/500000000) (-894617689/5000000000) (imul_py (-2060420037/10000000000) (-2059633401/10000000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-270398023/10000000000) (270398023/10000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1215595071/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-894617689/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-122228263/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1461334989/5000000000) := imul_px (-122228263/400000000) (-1461334989/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-144727309/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-537735041/10000000000) := imul_px (-144727309/2000000000) (-537735041/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-750708413/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (218291983/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1650499517/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4460891789/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (1924219423601374963/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30846835841235701329/1024000000000000000) := imul_nn (1924219423601374963/64000000000000000) (30846835841235701329/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5172311/1048576) (5233577/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5081/1024) (30633/1048576) (by norm_num) hx9
  have hc9r : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (688132307/2500000000) := cos_encl2 _ (5081/1024) (isub (2185292549/10000000000) (688132307/2500000000) (imul_nn (2468384001/10000000000) (154339861/625000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-70772863/2500000000) (70772863/2500000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1201752633/1250000000) := sin_encl2 _ (5081/1024) (iadd (-9762440013/10000000000) (-1201752633/1250000000) (imul_py (-9690298091/10000000000) (-4843081493/5000000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-36070961/5000000000) (36070961/5000000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (688132307/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1201752633/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (122706589/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (799780327/10000000000) := imul_nn (122706589/2000000000) (799780327/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1418296921/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2699189481/10000000000) := imul_px (-1418296921/5000000000) (-2699189481/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-34293867/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (101807231/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (58050649/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (440425577/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (806595558075486433/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16162996060277967291/512000000000000000) := imul_nn (806595558075486433/25600000000000000) (16162996060277967291/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (96163/1048576) (159837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (125/1024) (31837/1048576) (by norm_num) hx10
  have hc10r : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992511567/2000000000) := cos_encl2 _ (125/1024) (isub (4942020251/5000000000) (1992511567/2000000000) (imul_nn (992101167/1000000000) (9925586667/10000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-1155349/312500000) (1155349/312500000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519035679/10000000000) := sin_encl2 _ (125/1024) (iadd (457875263/5000000000) (1519035679/10000000000) (imul_nn (1217112471/10000000000) (608836867/5000000000) pt117.2 hd10.1 (by norm_num)) (imul_px (-60272389/2000000000) (60272389/2000000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1992511567/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519035679/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2611014457/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2728167723/10000000000) := imul_nn (2611014457/10000000000) (2728167723/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (4838179/200000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (83195183/2000000000) := imul_nn (4838179/200000000) (83195183/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2473838989/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3746240033/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (353157071/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2177678223/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (4199913570304705651/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33664051734828853257/1024000000000000000) := imul_nn (4199913570304705651/128000000000000000) (33664051734828853257/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1463701/1048576) (1530475/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (731/512) (33387/1048576) (by norm_num) hx11
  have hc11r : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (870447479/5000000000) := cos_encl2 _ (731/512) (isub (277467829/2500000000) (870447479/5000000000) (imul_nn (1425021779/10000000000) (285148899/2000000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-315150463/10000000000) (315150463/10000000000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (397729479/400000000) := sin_encl2 _ (731/512) (iadd (9847427391/10000000000) (397729479/400000000) (imul_nn (9892823559/10000000000) (9897840807/10000000000) pt120.2 hd11.1 (by norm_num)) (imul_px (-5674521/1250000000) (5674521/1250000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (870447479/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (397729479/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (277470739/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (45184499/1000000000) := imul_nn (277470739/10000000000) (45184499/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (2461882673/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1290371307/5000000000) := imul_nn (2461882673/10000000000) (1290371307/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (85978429/312500000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4198085023/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (633639363/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4758420837/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp124 rp125 h1 h2
  have hx12r : (8704627994204081689/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34885604456386268827/1024000000000000000) := imul_nn (8704627994204081689/256000000000000000) (34885604456386268827/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (169491/65536) (173805/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (1341/512) (2157/65536) (by norm_num) hx12
  have hc12r : (-1766044229/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-849704917/1000000000) := cos_encl2 _ (1341/512) (isub (-1766044229/2000000000) (-849704917/1000000000) (imul_py (-4332991039/5000000000) (-8661288237/10000000000) pt123.1 hd12.1 (by norm_num)) (imul_px (-164239067/10000000000) (164239067/10000000000) pt123.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (940427501/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2637645433/5000000000) := sin_encl2 _ (1341/512) (iadd (940427501/2000000000) (2637645433/5000000000) (imul_nn (623420347/1250000000) (998013119/2000000000) pt123.2 hd12.1 (by norm_num)) (imul_nx (-285225271/10000000000) (285225271/10000000000) pt123.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1766044229/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-849704917/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (940427501/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2637645433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-545597561/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-404013811/2000000000) := imul_px (-545597561/2500000000) (-404013811/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (1117875427/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (325947197/2500000000) := imul_nn (1117875427/10000000000) (325947197/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (142229871/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (68062999/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2143036121/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (48497677/80000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (8985017599184478297/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3600932402941505477/102400000000000000) := imul_nn (8985017599184478297/256000000000000000) (3600932402941505477/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3860641/1048576) (3931999/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3805/1024) (35679/1048576) (by norm_num) hx13
  have hc13r : (-268154569/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-512902183/625000000) := cos_encl2 _ (3805/1024) (isub (-268154569/312500000) (-512902183/625000000) (imul_py (-8396120781/10000000000) (-1678252071/2000000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-184825427/10000000000) (184825427/10000000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-571755249/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2571516389/5000000000) := sin_encl2 _ (3805/1024) (iadd (-571755249/1000000000) (-2571516389/5000000000) (imul_py (-5431864859/10000000000) (-5428720409/10000000000) pt126.2 hd13.1 (by norm_num)) (imul_nx (-285687631/10000000000) (285687631/10000000000) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-268154569/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-512902183/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-571755249/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2571516389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1013706801/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-931377529/5000000000) := imul_px (-1013706801/5000000000) (-931377529/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1350881757/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-145925277/1250000000) := imul_px (-1350881757/10000000000) (-145925277/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-729247059/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (31526091/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (587038097/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4894807409/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp130 rp131 h1 h2
  have hx14r : (115557722820487037/3200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4631215731310144741/128000000000000000) := imul_nn (115557722820487037/3200000000000000) (4631215731310144741/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1230893/262144) (1249235/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1211/256) (9171/262144) (by norm_num) hx14
  have hc14r : (-338223/20000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (530576557/10000000000) := cos_encl2 _ (1211/256) (isub (-338223/20000000) (530576557/10000000000) (imul_nn (18067721/1000000000) (180787847/10000000000) pt129.1 hd14.1 (by norm_num)) (imul_nx (-34978871/1000000000) (34978871/1000000000) pt129.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2501172611/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9985922257/10000000000) := sin_encl2 _ (1211/256) (iadd (-2501172611/2500000000) (-9985922257/10000000000) (imul_py (-1999673131/2000000000) (-4996123523/5000000000) pt129.2 hd14.1 (by norm_num)) (imul_px (-6324789/10000000000) (6324789/10000000000) pt129.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (-338223/20000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (530576557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2501172611/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9985922257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (-7664899/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (120240661/10000000000) := imul_px (-7664899/2000000000) (120240661/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-566822343/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-542903503/2500000000) := imul_px (-566822343/2500000000) (-542903503/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1496818613/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (435501571/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (667901113/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (2723193397/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-95265969/5000000000) (20464317/312500000) hM hS14 (by norm_num)
  have e2 := imul_nn (1827857499/2000000000) (37334875099/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (-53654293/1000000000) (841684627/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (8412212627/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (39673102497/10000000000) := iadd (8412212627/10000000000) (39673102497/10000000000) (iadd (8948755557/10000000000) (37989733243/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4104264943/2000000000) (5970709527/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-148924639/1250000000) (-140885391/5000000000) hM hI14 (by norm_num)
  have f3 := icmul (-3967756401/1250000000) (-3800324521/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (2032608447/2000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (38904157847/10000000000) := isub (2032608447/2000000000) (38904157847/10000000000) (isub (-20239553933/10000000000) (7162106639/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-5260529/1000000000) (16766967/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-1243377949/400000000) (-14857741961/5000000000) hT hi14 (by norm_num)
  have hY := iadd (-6227410803/2000000000) (-5939743391/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-52542733/1000000000) (824247383/5000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (916149661/10000000000) (991939101/10000000000) hM hi14 (by norm_num)
  have hYI := isub (-1517366431/10000000000) (146469021/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-259/1024) (-243/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1882159585953/10000000000) (-74991217041/400000000) hm hsq (by norm_num)
  have hwi := imul_nn (17104492187/10000000000) (4284362793/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-22631211273/10000000000) (1442656313/2000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-2428472557/5000000000) (-371443549/1000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-27488156387/10000000000) (139953843/400000000) g1 g2 (by norm_num)
  have g3 := imul_px (-82098021/10000000000) (64394327/2500000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (407129944257/10000000000) (106685010641/2500000000) hw hi14 (by norm_num)
  have hZI := isub (-85364428117/2000000000) (-406872366949/10000000000) g3 g4 (by norm_num)
  have hPR2 : (184783609/80000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (5526245597/1000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3628130851/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (4655122717/1250000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (184783609/80000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3628130851/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (9/16) (37/64) (14039/1024) (3802097/16777216) (184783609/80000000) (3628130851/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (14039/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (14039/1024) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp132 rp133 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4865546633946774263/512000000000000000) := imul_nn (1214047286749113021/128000000000000000) (4865546633946774263/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3357077/1048576) (3376747/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (411/128) (9835/1048576) (by norm_num) hx2
  have hc2r : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246128547/1250000000) := cos_encl2 _ (411/128) (isub (-1996493001/2000000000) (-1246128547/1250000000) (imul_py (-1995193219/2000000000) (-4987763643/5000000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-649891/1000000000) (649891/1000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-149823477/2500000000) := sin_encl2 _ (411/128) (iadd (-786461279/10000000000) (-149823477/2500000000) (imul_py (-692892833/10000000000) (-346431177/5000000000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-46784223/5000000000) (46784223/5000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1246128547/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-149823477/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1671648363/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6605659241/10000000000) := imul_px (-1671648363/2500000000) (-6605659241/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-21071937/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-198551513/5000000000) := imul_px (-21071937/400000000) (-198551513/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (828351637/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3394340759/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-21071937/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-198551513/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp134 rp135 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15423417920624076961/1024000000000000000) := imul_nn (1924219423600562267/128000000000000000) (15423417920624076961/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2586155/1048576) (2616789/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5081/2048) (15317/1048576) (by norm_num) hx3
  have hc3r : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1951386813/2500000000) := cos_encl2 _ (5081/2048) (isub (-1996414389/2500000000) (-1951386813/2500000000) (imul_py (-1974005903/2500000000) (-1973795299/2500000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-11204243/1250000000) (11204243/1250000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6251529257/10000000000) := sin_encl2 _ (5081/2048) (iadd (6020193377/10000000000) (6251529257/10000000000) (imul_nn (3067766993/5000000000) (767023581/1250000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-115340609/10000000000) (115340609/10000000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1951386813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6251529257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-846262417/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-162619451/400000000) := imul_px (-846262417/2000000000) (-162619451/400000000) hp3 hc3 (by norm_num)
  have hi3 : (156779613/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3312460009/10000000000) := imul_nn (156779613/500000000) (3312460009/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-917905537/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-167786379/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (521758767/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2915356983/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp136 rp137 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (973109326788731521/51200000000000000) := imul_nn (2428094573499854937/128000000000000000) (973109326788731521/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31425/262144) (41023/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (283/2048) (4799/262144) (by norm_num) hx4
  have hc4r : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (620618423/625000000) := cos_encl2 _ (283/2048) (isub (9877802113/10000000000) (620618423/625000000) (imul_nn (1980603717/2000000000) (1238084787/1250000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-3152059/1250000000) (3152059/1250000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1558764803/10000000000) := sin_encl2 _ (283/2048) (iadd (5979447/50000000) (1558764803/10000000000) (imul_nn (1377211693/10000000000) (137744251/1000000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-181322293/10000000000) (181322293/10000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (620618423/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1558764803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (542122047/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1113829893/2500000000) := imul_nn (542122047/1250000000) (1113829893/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (26253533/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (174845643/2500000000) := imul_nn (26253533/500000000) (174845643/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3419070839/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (473021757/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (626772899/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (722947911/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp138 rp139 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2259489885267482461/102400000000000000) := imul_nn (5637861007253384001/256000000000000000) (2259489885267482461/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3327019/1048576) (3371989/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3271/1024) (22485/1048576) (by norm_num) hx5
  have hc5r : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246561671/1250000000) := cos_encl2 _ (3271/1024) (isub (-1249674831/1250000000) (-1246561671/1250000000) (imul_py (-1997218791/2000000000) (-9983798061/10000000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-11304693/10000000000) (11304693/10000000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889557/156250000) := sin_encl2 _ (3271/1024) (iadd (-741323811/10000000000) (-4889557/156250000) (imul_py (-527188333/10000000000) (-263533563/5000000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-107067739/5000000000) (107067739/5000000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1246561671/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4889557/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3942713033/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-14981323/39062500) := imul_px (-3942713033/10000000000) (-14981323/39062500) hp5 hc5 (by norm_num)
  have hi5 : (-146179379/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-30086791/2500000000) := imul_px (-146179379/5000000000) (-30086791/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-261821097/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-6380579/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2841505737/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3494392391/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp140 rp141 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5030902237701031771/204800000000000000) := imul_nn (6276533420702604863/256000000000000000) (5030902237701031771/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2971743/524288) (2996641/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11657/2048) (12449/524288) (by norm_num) hx6
  have hc6r : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8434578667/10000000000) := cos_encl2 _ (11657/2048) (isub (2041879477/2500000000) (8434578667/10000000000) (imul_nn (4149939039/5000000000) (8302218497/10000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-13236017/1000000000) (13236017/1000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343906759/2500000000) := sin_encl2 _ (11657/2048) (iadd (-1442865973/2500000000) (-1343906759/2500000000) (imul_py (-2787165587/5000000000) (-2786379877/5000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-98566359/5000000000) (98566359/5000000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8434578667/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1343906759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1409394731/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2993607447/10000000000) := imul_nn (1409394731/5000000000) (2993607447/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-32006447/156250000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-463811681/2500000000) := imul_px (-32006447/156250000) (-463811681/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (573786817/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (588512563/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (793093129/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1639145667/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp142 rp143 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6829658145650011989/256000000000000000) := imul_nn (6816523252137489637/256000000000000000) (6829658145650011989/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1566887/1048576) (1620825/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3113/2048) (26969/1048576) (by norm_num) hx7
  have hc7r : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30576589/400000000) := cos_encl2 _ (3113/2048) (isub (250516979/10000000000) (30576589/400000000) (imul_nn (101476383/2000000000) (507549789/10000000000) pt108.1 hd7.1 (by norm_num)) (imul_px (-32108117/1250000000) (32108117/1250000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000033071/2000000000) := sin_encl2 _ (3113/2048) (iadd (2492688529/2500000000) (2000033071/2000000000) (imul_nn (2495952029/2500000000) (1997422271/2000000000) pt108.2 hd7.1 (by norm_num)) (imul_px (-6527/5000000) (6527/5000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (30576589/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2000033071/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (15779383/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (124087193/5000000000) := imul_nn (15779383/2000000000) (124087193/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3140153401/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (81166179/250000000) := imul_nn (3140153401/10000000000) (81166179/250000000) hp7 hs7 (by norm_num)
  have hS7 : (2374044183/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3190737201/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (393324653/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4885792827/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp144 rp145 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29193279803655726353/1024000000000000000) := imul_nn (7284283720501190203/256000000000000000) (29193279803655726353/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482833/1048576) (3540783/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6859/2048) (28975/1048576) (by norm_num) hx8
  have hc8r : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1215595071/1250000000) := cos_encl2 _ (6859/2048) (isub (-9842366479/10000000000) (-1215595071/1250000000) (imul_py (-4892715741/5000000000) (-1956339113/2000000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-56934997/10000000000) (56934997/10000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-894617689/5000000000) := sin_encl2 _ (6859/2048) (iadd (-116540903/500000000) (-894617689/5000000000) (imul_py (-2060420037/10000000000) (-2059633401/10000000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-270398023/10000000000) (270398023/10000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1215595071/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-894617689/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1479009039/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-707308691/2500000000) := imul_px (-1479009039/5000000000) (-707308691/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-700502463/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-13013603/250000000) := imul_px (-700502463/10000000000) (-13013603/250000000) hp8 hs8 (by norm_num)
  have hS8 : (-116794779/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (361502437/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3232744067/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4365248707/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp146 rp147 h1 h2
  have hx9r : (1924219423601374963/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30846835841235701329/1024000000000000000) := imul_nn (1924219423601374963/64000000000000000) (30846835841235701329/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5172311/1048576) (5233577/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5081/1024) (30633/1048576) (by norm_num) hx9
  have hc9r : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (688132307/2500000000) := cos_encl2 _ (5081/1024) (isub (2185292549/10000000000) (688132307/2500000000) (imul_nn (2468384001/10000000000) (154339861/625000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-70772863/2500000000) (70772863/2500000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1201752633/1250000000) := sin_encl2 _ (5081/1024) (iadd (-9762440013/10000000000) (-1201752633/1250000000) (imul_py (-9690298091/10000000000) (-4843081493/5000000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-36070961/5000000000) (36070961/5000000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (688132307/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1201752633/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (592826793/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (154557719/2000000000) := imul_nn (592826793/10000000000) (154557719/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2740861831/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2608094409/10000000000) := imul_px (-2740861831/10000000000) (-2608094409/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (4426449/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (141786379/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (122970559/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (878577149/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp148 rp149 h1 h2
  have hx10r : (806595558075486433/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16162996060277967291/512000000000000000) := imul_nn (806595558075486433/25600000000000000) (16162996060277967291/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (96163/1048576) (159837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (125/1024) (31837/1048576) (by norm_num) hx10
  have hc10r : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992511567/2000000000) := cos_encl2 _ (125/1024) (isub (4942020251/5000000000) (1992511567/2000000000) (imul_nn (992101167/1000000000) (9925586667/10000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-1155349/312500000) (1155349/312500000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519035679/10000000000) := sin_encl2 _ (125/1024) (iadd (457875263/5000000000) (1519035679/10000000000) (imul_nn (1217112471/10000000000) (608836867/5000000000) pt117.2 hd10.1 (by norm_num)) (imul_px (-60272389/2000000000) (60272389/2000000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1992511567/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519035679/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (503749071/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1315879467/5000000000) := imul_nn (503749071/2000000000) (1315879467/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (14585017/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (401276037/10000000000) := imul_nn (14585017/625000000) (401276037/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2527598253/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1883024983/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (181310627/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (431686067/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp150 rp151 h1 h2
  have hx11r : (4199913570304705651/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33664051734828853257/1024000000000000000) := imul_nn (4199913570304705651/128000000000000000) (33664051734828853257/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1463701/1048576) (1530475/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (731/512) (33387/1048576) (by norm_num) hx11
  have hc11r : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (870447479/5000000000) := cos_encl2 _ (731/512) (isub (277467829/2500000000) (870447479/5000000000) (imul_nn (1425021779/10000000000) (285148899/2000000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-315150463/10000000000) (315150463/10000000000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (397729479/400000000) := sin_encl2 _ (731/512) (iadd (9847427391/10000000000) (397729479/400000000) (imul_nn (9892823559/10000000000) (9897840807/10000000000) pt120.2 hd11.1 (by norm_num)) (imul_px (-5674521/1250000000) (5674521/1250000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (870447479/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (397729479/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (267267093/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (17409153/400000000) := imul_nn (267267093/10000000000) (17409153/400000000) hp11 hc11 (by norm_num)
  have hi11 : (2371349959/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (497167657/2000000000) := imul_nn (2371349959/10000000000) (497167657/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1397432673/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4201278791/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3096592467/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (232213431/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp152 rp153 h1 h2
  have hx12r : (8704627994204081689/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34885604456386268827/1024000000000000000) := imul_nn (8704627994204081689/256000000000000000) (34885604456386268827/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (169491/65536) (173805/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (1341/512) (2157/65536) (by norm_num) hx12
  have hc12r : (-1766044229/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-849704917/1000000000) := cos_encl2 _ (1341/512) (isub (-1766044229/2000000000) (-849704917/1000000000) (imul_py (-4332991039/5000000000) (-8661288237/10000000000) pt123.1 hd12.1 (by norm_num)) (imul_px (-164239067/10000000000) (164239067/10000000000) pt123.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (940427501/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2637645433/5000000000) := sin_encl2 _ (1341/512) (iadd (940427501/2000000000) (2637645433/5000000000) (imul_nn (623420347/1250000000) (998013119/2000000000) pt123.2 hd12.1 (by norm_num)) (imul_nx (-285225271/10000000000) (285225271/10000000000) pt123.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1766044229/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-849704917/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (940427501/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2637645433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-16400619/78125000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1943139767/10000000000) := imul_px (-16400619/78125000) (-1943139767/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1075303931/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (125413717/1000000000) := imul_nn (1075303931/10000000000) (125413717/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (347793057/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (141133689/625000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2085948199/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (589840579/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp154 rp155 h1 h2
  have hx13r : (8985017599184478297/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3600932402941505477/102400000000000000) := imul_nn (8985017599184478297/256000000000000000) (3600932402941505477/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3860641/1048576) (3931999/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3805/1024) (35679/1048576) (by norm_num) hx13
  have hc13r : (-268154569/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-512902183/625000000) := cos_encl2 _ (3805/1024) (isub (-268154569/312500000) (-512902183/625000000) (imul_py (-8396120781/10000000000) (-1678252071/2000000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-184825427/10000000000) (184825427/10000000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-571755249/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2571516389/5000000000) := sin_encl2 _ (3805/1024) (iadd (-571755249/1000000000) (-2571516389/5000000000) (imul_py (-5431864859/10000000000) (-5428720409/10000000000) pt126.2 hd13.1 (by norm_num)) (imul_nx (-285687631/10000000000) (285687631/10000000000) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-268154569/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-512902183/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-571755249/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2571516389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-973883427/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1789577023/10000000000) := imul_px (-973883427/5000000000) (-1789577023/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-648906249/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-560770503/5000000000) := imul_px (-648906249/5000000000) (-560770503/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-62609037/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (468562001/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (28740839/100000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (298554049/625000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-39534919/2000000000) (422611/8000000) hM hS13 (by norm_num)
  have e2 := imul_nn (39327796491/10000000000) (65490629593/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-12660484551/5000000000) (-23264501299/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6904576397/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (10688598011/2500000000) := iadd (6904576397/5000000000) (10688598011/2500000000) (iadd (4891265237/1250000000) (66018893343/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-17167349033/10000000000) (6423966731/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-2015239831/10000000000) (-145949573/1250000000) hM hI13 (by norm_num)
  have f3 := icmul (-8435781237/5000000000) (-7290016539/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-1419719371/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (6327692259/2500000000) := isub (-1419719371/10000000000) (6327692259/2500000000) (isub (-15999752449/10000000000) (4219603281/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (145403133/2000000000) (410857071/5000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-4448239663/2500000000) (-30693423/20000000) hT hi13 (by norm_num)
  have hY := iadd (-17065942987/10000000000) (-7262498679/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6675951871/2500000000) (-24487844967/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (455626033/10000000000) (68439331/1250000000) hM hi13 (by norm_num)
  have hYI := isub (-6812830533/2500000000) (-24943471/10000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1882135171891/10000000000) (-937378005981/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10690307617/5000000000) (12853088379/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (335502028273/10000000000) (22912253141/625000000) hw hr13 (by norm_num)
  have g2 := imul_px (-834044937/2500000000) (-2397923671/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (13286633941/400000000) (72839625317/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-78233811/156250000) (-239139111/625000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (105130787183/5000000000) (244265854901/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-49854563761/2000000000) (-107043900071/5000000000) g3 g4 (by norm_num)
  have hPR2 : (5800229933/2500000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (26810983457/5000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2363528361/2500000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (37564072409/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5800229933/2500000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2363528361/2500000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (37/64) (19/32) (14039/1024) (3808217/16777216) (5800229933/2500000000) (2363528361/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (14039/1024) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14039/1024) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (4865546633933998773/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (4865546633933998773/512000000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3376241/1048576) (3395471/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6613/2048) (9615/1048576) (by norm_num) hx2
  have hc2r : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953396841/10000000000) := cos_encl2 _ (6613/2048) (isub (-398793029/400000000) (-9953396841/10000000000) (imul_py (-2490455171/2500000000) (-4980700941/5000000000) pt156.1 hd2.1 (by norm_num)) (imul_nx (-8005041/10000000000) (8005041/10000000000) pt156.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-781617409/10000000000) := sin_encl2 _ (6613/2048) (iadd (-241086377/2500000000) (-781617409/10000000000) (imul_py (-87299981/1000000000) (-872963107/10000000000) pt156.2 hd2.1 (by norm_num)) (imul_nx (-45672849/5000000000) (45672849/5000000000) pt156.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953396841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-781617409/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3375423567/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6667119643/10000000000) := imul_px (-3375423567/5000000000) (-6667119643/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-652985247/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-523553603/10000000000) := imul_px (-652985247/10000000000) (-523553603/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1624576433/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3332880357/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-652985247/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-523553603/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (7711708960299255971/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (7711708960299255971/512000000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2616783/1048576) (2647601/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5141/2048) (15409/1048576) (by norm_num) hx3
  have hc3r : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399238719/500000000) := cos_encl2 _ (5141/2048) (isub (-8159115381/10000000000) (-399238719/500000000) (imul_py (-1614476137/2000000000) (-2017877269/2500000000) pt157.1 hd3.1 (by norm_num)) (imul_px (-10841837/1250000000) (10841837/1250000000) pt157.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6020884731/10000000000) := sin_encl2 _ (5141/2048) (iadd (1156599493/2000000000) (6020884731/10000000000) (imul_nn (1475405613/2500000000) (184445617/312500000) pt157.2 hd3.1 (by norm_num)) (imul_nx (-118624987/10000000000) (118624987/10000000000) pt157.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-399238719/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6020884731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-274879609/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4230841741/10000000000) := imul_px (-274879609/625000000) (-4230841741/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (191512511/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1622743019/5000000000) := imul_nn (191512511/625000000) (1622743019/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-574460439/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-112245173/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2411214929/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (544386487/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (9731093267874525681/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (9731093267874525681/512000000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (41021/262144) (50627/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (179/1024) (4803/262144) (by norm_num) hx4
  have hc4r : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (617466881/625000000) := cos_encl2 _ (179/1024) (isub (9814087519/10000000000) (617466881/625000000) (imul_nn (4922976179/5000000000) (9847605257/10000000000) pt158.1 hd4.1 (by norm_num)) (imul_px (-31864839/10000000000) (31864839/10000000000) pt158.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (239948223/1250000000) := sin_encl2 _ (179/1024) (iadd (1558438399/10000000000) (239948223/1250000000) (imul_nn (869433067/5000000000) (1739158049/10000000000) pt158.2 hd4.1 (by norm_num)) (imul_px (-36085547/2000000000) (36085547/2000000000) pt158.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (617466881/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (239948223/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1100839137/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (283109907/625000000) := imul_nn (1100839137/2500000000) (283109907/625000000) hp4 hc4 (by norm_num)
  have hi4 : (87404457/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (176026851/2000000000) := imul_nn (87404457/1250000000) (176026851/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (325443567/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (453974641/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (622090117/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (360206669/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (22594898852649231513/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (22594898852649231513/1024000000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3371609/1048576) (3416487/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6629/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1241508811/1250000000) := cos_encl2 _ (6629/2048) (isub (-9975043057/10000000000) (-1241508811/1250000000) (imul_py (-9954696433/10000000000) (-1244052139/1250000000) pt159.1 hd5.1 (by norm_num)) (imul_nx (-79479/39062500) (79479/39062500) pt159.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-46097243/625000000) := sin_encl2 _ (6629/2048) (iadd (-1163824607/10000000000) (-46097243/625000000) (imul_py (-9507991/100000000) (-190116279/2000000000) pt159.2 hd5.1 (by norm_num)) (imul_nx (-213025507/10000000000) (213025507/10000000000) pt159.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1241508811/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-46097243/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2017038981/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3916946351/10000000000) := imul_px (-2017038981/5000000000) (-3916946351/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-47067057/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-290872567/10000000000) := imul_px (-47067057/1000000000) (-290872567/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-194910573/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-285149223/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (527956003/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3311194123/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6r : (25154511188479551719/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (25154511188479551719/1024000000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5993025/1048576) (6043071/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5877/1024) (25023/1048576) (by norm_num) hx6
  have hc6r : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1085040417/1250000000) := cos_encl2 _ (5877/1024) (isub (8430896291/10000000000) (1085040417/1250000000) (imul_nn (1069298947/1250000000) (8556828051/10000000000) pt160.1 hd6.1 (by norm_num)) (imul_nx (-24699057/2000000000) (24699057/2000000000) pt160.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4969334737/10000000000) := sin_encl2 _ (5877/1024) (iadd (-5379205009/10000000000) (-4969334737/10000000000) (imul_py (-64687583/125000000) (-2586766553/5000000000) pt160.2 hd6.1 (by norm_num)) (imul_px (-204198369/10000000000) (204198369/10000000000) pt160.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1085040417/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4969334737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2992297981/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3168297923/10000000000) := imul_nn (2992297981/10000000000) (3168297923/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-7669521/39062500) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1763718801/10000000000) := imul_px (-7669521/39062500) (-1763718801/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2212655689/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (28831487/100000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (676382639/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (773737661/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (27318632582574426781/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (27318632582574426781/1024000000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1620687/1048576) (1674545/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1609/1024) (26929/1048576) (by norm_num) hx7
  have hc7r : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (50377839/2000000000) := cos_encl2 _ (1609/1024) (isub (-261742283/10000000000) (50377839/2000000000) (imul_py (-4927357/10000000000) (-4925731/10000000000) pt161.1 hd7.1 (by norm_num)) (imul_px (-128407463/5000000000) (128407463/5000000000) pt161.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000125329/10000000000) := sin_encl2 _ (1609/1024) (iadd (2499143637/2500000000) (10000125329/10000000000) (imul_nn (999670109/1000000000) (9999998787/10000000000) pt161.2 hd7.1 (by norm_num)) (imul_nx (-63271/5000000000) (63271/5000000000) pt161.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (50377839/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10000125329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-3504019/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (42151411/5000000000) := imul_px (-3504019/400000000) (42151411/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3245478391/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (836715903/2500000000) := imul_nn (3245478391/10000000000) (836715903/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1062527607/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1483725761/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (392186103/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2447169467/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (29193279803630091139/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (29193279803630091139/1024000000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1770163/524288) (1798989/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6971/2048) (14413/524288) (by norm_num) hx8
  have hc8r : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1916653649/2000000000) := cos_encl2 _ (6971/2048) (isub (-304045027/312500000) (-1916653649/2000000000) (imul_py (-9658179309/10000000000) (-48272649/50000000) pt162.1 hd8.1 (by norm_num)) (imul_nx (-14252311/2000000000) (14252311/2000000000) pt162.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1162862501/5000000000) := sin_encl2 _ (6971/2048) (iadd (-357215389/1250000000) (-1162862501/5000000000) (imul_py (-1296106907/5000000000) (-25912343/100000000) pt162.2 hd8.1 (by norm_num)) (imul_nx (-132754649/5000000000) (132754649/5000000000) pt162.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1916653649/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1162862501/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3020647167/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-576029203/2000000000) := imul_px (-3020647167/10000000000) (-576029203/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-443610961/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-139794221/2000000000) := imul_px (-443610961/5000000000) (-139794221/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-895591953/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (87305507/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (758659777/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4195367829/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (7711708960302513019/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15453080452411901663/512000000000000000) := imul_nn (7711708960302513019/256000000000000000) (15453080452411901663/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5233419/1048576) (5294325/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10281/2048) (30453/1048576) (by norm_num) hx9
  have hc9r : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3304800949/10000000000) := cos_encl2 _ (10281/2048) (isub (42967931/156250000) (3304800949/10000000000) (imul_nn (302673577/1000000000) (3028012763/10000000000) pt163.1 hd9.1 (by norm_num)) (imul_nx (-138394093/5000000000) (138394093/5000000000) pt163.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1887715521/2000000000) := sin_encl2 _ (10281/2048) (iadd (-4809238727/5000000000) (-1887715521/2000000000) (imul_py (-595658573/625000000) (-9526517891/10000000000) pt163.2 hd9.1 (by norm_num)) (imul_px (-43970143/5000000000) (43970143/5000000000) pt163.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3304800949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1887715521/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (772062963/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (60015593/625000000) := imul_nn (772062963/10000000000) (60015593/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-2794763797/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1324966381/5000000000) := imul_px (-2794763797/10000000000) (-1324966381/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-12352899/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (209510999/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (239875311/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1545435067/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (3232599212053027129/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8097040479516699477/256000000000000000) := imul_nn (3232599212053027129/102400000000000000) (8097040479516699477/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159477/1048576) (223499/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (187/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9889157851/10000000000) := cos_encl2 _ (187/1024) (isub (1954739043/2000000000) (9889157851/10000000000) (imul_nn (9829135367/10000000000) (9833717699/10000000000) pt164.1 hd10.1 (by norm_num)) (imul_px (-6930019/1250000000) (6930019/1250000000) pt164.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (264530377/1250000000) := sin_encl2 _ (187/1024) (iadd (757493979/5000000000) (264530377/1250000000) (imul_nn (907596183/5000000000) (113502413/625000000) pt164.2 hd10.1 (by norm_num)) (imul_px (-37525551/1250000000) (37525551/1250000000) pt164.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9889157851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (264530377/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2581865129/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2708067717/10000000000) := imul_nn (2581865129/10000000000) (2708067717/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (200103159/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (72439553/1250000000) := imul_nn (200103159/5000000000) (72439553/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2458336139/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (469452839/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (640081629/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2124951491/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (16832025867401587963/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16864397453597216679/512000000000000000) := imul_nn (16832025867401587963/512000000000000000) (16864397453597216679/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1529965/1048576) (1596307/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3053/2048) (33171/1048576) (by norm_num) hx11
  have hc11r : (484151367/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115210973/10000000000) := cos_encl2 _ (3053/2048) (isub (484151367/10000000000) (1115210973/10000000000) (imul_nn (799481053/10000000000) (799881287/10000000000) pt165.1 hd11.1 (by norm_num)) (imul_px (-157664843/5000000000) (157664843/5000000000) pt165.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (993766683/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9993261873/10000000000) := sin_encl2 _ (3053/2048) (iadd (993766683/1000000000) (9993261873/10000000000) (imul_nn (498148527/500000000) (9967958163/10000000000) pt165.2 hd11.1 (by norm_num)) (imul_px (-2530371/1000000000) (2530371/1000000000) pt165.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (484151367/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1115210973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (993766683/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9993261873/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (121039111/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (18090641/625000000) := imul_nn (121039111/10000000000) (18090641/625000000) hp11 hc11 (by norm_num)
  have hi11 : (248444277/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (648431613/2500000000) := imul_nn (248444277/1000000000) (648431613/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (10317501/40000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (505634121/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3124524399/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4718677943/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp124 rp125 h1 h2
  have hx12r : (34885604456360577457/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17476348467965284469/512000000000000000) := imul_nn (34885604456360577457/1024000000000000000) (17476348467965284469/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1390185/524288) (1424791/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (2749/1024) (17303/524288) (by norm_num) hx12
  have hc12r : (-4559669413/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8823183131/10000000000) := cos_encl2 _ (2749/1024) (isub (-4559669413/5000000000) (-8823183131/10000000000) (imul_py (-8973704493/10000000000) (-1121102183/1250000000) pt166.1 hd12.1 (by norm_num)) (imul_px (-145634333/10000000000) (145634333/10000000000) pt166.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4114219011/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (941787579/2000000000) := sin_encl2 _ (2749/1024) (iadd (4114219011/10000000000) (941787579/2000000000) (imul_nn (882075373/2000000000) (4412780041/10000000000) pt166.2 hd12.1 (by norm_num)) (imul_nx (-148078927/5000000000) (148078927/5000000000) pt166.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4559669413/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8823183131/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4114219011/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (941787579/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1126922857/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1048801699/5000000000) := imul_px (-1126922857/5000000000) (-1048801699/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (978105027/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1163814581/10000000000) := imul_nn (978105027/10000000000) (1163814581/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (5086399/156250000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (194746957/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2051314713/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1470623131/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (36009324029389349361/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1803928883103327019/51200000000000000) := imul_nn (36009324029389349361/1024000000000000000) (1803928883103327019/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (982867/262144) (1000621/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (1937/512) (8877/262144) (by norm_num) hx13
  have hc13r : (-8213995381/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1951017583/2500000000) := cos_encl2 _ (1937/512) (isub (-8213995381/10000000000) (-1951017583/2500000000) (imul_py (-100141619/125000000) (-8006736193/10000000000) pt167.1 hd13.1 (by norm_num)) (imul_nx (-202665861/10000000000) (202665861/10000000000) pt167.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6256152381/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1427536137/2500000000) := sin_encl2 _ (1937/512) (iadd (-6256152381/10000000000) (-1427536137/2500000000) (imul_py (-5984864187/10000000000) (-2990716371/5000000000) pt167.2 hd13.1 (by norm_num)) (imul_nx (-135644097/5000000000) (135644097/5000000000) pt167.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8213995381/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1951017583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6256152381/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1427536137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-194071441/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-442855869/2500000000) := imul_px (-194071441/1000000000) (-442855869/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1478136341/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-259225857/2000000000) := imul_px (-1478136341/10000000000) (-259225857/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-807592437/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (88023047/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (524898617/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4586363239/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp130 rp131 h1 h2
  have hx14r : (463121573130692981/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2320061274898799627/64000000000000000) := imul_nn (463121573130692981/12800000000000000) (2320061274898799627/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4996929/1048576) (5070015/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (9831/2048) (36543/1048576) (by norm_num) hx14
  have hc14r : (33138719/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1225063867/10000000000) := cos_encl2 _ (9831/2048) (isub (33138719/625000000) (1225063867/10000000000) (imul_nn (877375123/10000000000) (109738531/1250000000) pt168.1 hd14.1 (by norm_num)) (imul_nx (-347155619/10000000000) (347155619/10000000000) pt168.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4995992263/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9924744899/10000000000) := sin_encl2 _ (9831/2048) (iadd (-4995992263/5000000000) (-9924744899/10000000000) (imul_py (-9961389317/10000000000) (-2488835027/2500000000) pt168.2 hd14.1 (by norm_num)) (imul_px (-30595209/10000000000) (30595209/10000000000) pt168.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (33138719/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1225063867/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4995992263/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9924744899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (57652767/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (27762721/1000000000) := imul_nn (57652767/5000000000) (27762721/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2264409923/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1079154961/5000000000) := imul_px (-2264409923/10000000000) (-1079154961/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-74993967/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (56709163/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (180041581/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (2428053317/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp170 rp171 h1 h2
  have hx15r : (38018316773260743569/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74397332282648947/2000000000000000) := imul_nn (38018316773260743569/1024000000000000000) (74397332282648947/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (2994383/524288) (3031857/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (5885/1024) (18737/524288) (by norm_num) hx15
  have hc15r : (4204478277/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8779545877/10000000000) := cos_encl2 _ (5885/1024) (isub (4204478277/5000000000) (8779545877/10000000000) (imul_nn (1718301237/2000000000) (4298498123/5000000000) pt169.1 hd15.1 (by norm_num)) (imul_nx (-182549631/10000000000) (182549631/10000000000) pt169.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-5415238551/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-959499563/2000000000) := sin_encl2 _ (5885/1024) (iadd (-5415238551/10000000000) (-959499563/2000000000) (imul_py (-5107999173/10000000000) (-5104737193/10000000000) pt169.2 hd15.1 (by norm_num)) (imul_px (-153619689/5000000000) (153619689/5000000000) pt169.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4204478277/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (8779545877/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-5415238551/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-959499563/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1757171119/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (478476997/2500000000) := imul_nn (1757171119/10000000000) (478476997/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-1180501641/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-100250543/1000000000) := imul_px (-1180501641/10000000000) (-100250543/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (257291779/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (591895323/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-820418479/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1425547887/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3377441/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1763489/8388608) := rpow_mid 16 (by norm_num) rp173 rp174 h1 h2
  have hx16r : (19462186535755551419/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4874904120879668577/128000000000000000) := imul_nn (19462186535755551419/512000000000000000) (4874904120879668577/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (328169/1048576) (405015/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (179/512) (38423/1048576) (by norm_num) hx16
  have hc16r : (9263244751/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (952057953/1000000000) := cos_encl2 _ (179/512) (isub (9263244751/10000000000) (952057953/1000000000) (imul_nn (1173594803/1250000000) (9395065857/10000000000) pt172.1 hd16.1 (by norm_num)) (imul_px (-125513673/10000000000) (125513673/10000000000) pt172.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3078745123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3769572053/10000000000) := sin_encl2 _ (179/512) (iadd (3078745123/10000000000) (3769572053/10000000000) (imul_nn (3423008787/10000000000) (3425308389/10000000000) pt172.2 hd16.1 (by norm_num)) (imul_px (-21516479/625000000) (21516479/625000000) pt172.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (9263244751/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (952057953/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3078745123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3769572053/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (233099331/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (200145689/1000000000) := imul_nn (233099331/1250000000) (200145689/1000000000) hp16 hc16 (by norm_num)
  have hi16 : (309892893/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (792455537/10000000000) := imul_nn (309892893/5000000000) (792455537/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2122086427/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2184519091/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-200632693/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (69312607/312500000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-382290841/2000000000) (-895255211/10000000000) hM hS16 (by norm_num)
  have e2 := imul_px (-344494563/1250000000) (6093444563/2000000000) hT hI16 (by norm_num)
  have e3 := icmul (233099331/78125000) (200145689/62500000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (25169303659/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (15398819461/2500000000) := iadd (25169303659/10000000000) (15398819461/2500000000) (iadd (-4667410709/10000000000) (7392991901/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1454686101/500000000) (60014542059/10000000000) hT hS16 (by norm_num)
  have f2 := imul_nx (-485188249/5000000000) (21944201/2500000000) hM hI16 (by norm_num)
  have f3 := icmul (309892893/312500000) (792455537/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (1020416039/625000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (51068345981/10000000000) := isub (1020416039/625000000) (51068345981/10000000000) (isub (226608947/78125000) (60984918557/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-87563739/1000000000) (-393355121/5000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (1699447783/2000000000) (10885429281/10000000000) hT hi16 (by norm_num)
  have hY := iadd (304864061/400000000) (10098719039/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1278313089/500000000) (2749266857/1000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-173349649/5000000000) (-2042751/78125000) hM hi16 (by norm_num)
  have hYI := isub (6456933477/2500000000) (6959841967/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-259/1024) (-243/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-472349100113/2500000000) (-117625208497/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (17137451171/10000000000) (2682876587/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-378154544363/10000000000) (-8773874371/250000000) hw hr16 (by norm_num)
  have g2 := imul_nn (66384679/625000000) (850424163/5000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-377092389499/10000000000) (-174627063257/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1597891361/5000000000) (859145893/2000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-149726263913/10000000000) (-58321945841/5000000000) hw hi16 (by norm_num)
  have hZI := isub (29959918601/2500000000) (77010996689/5000000000) g3 g4 (by norm_num)
  have hPR2 : (18155921277/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (27982722587/5000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (151556883/500000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (3895667691/1000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18155921277/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (151556883/500000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (9/16) (37/64) (7033/512) (1763489/8388608) (18155921277/10000000000) (151556883/500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (14039/1024) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14039/1024) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp132 rp133 h1 h2
  have hx2r : (4865546633933998773/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (4865546633933998773/512000000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3376241/1048576) (3395471/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6613/2048) (9615/1048576) (by norm_num) hx2
  have hc2r : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953396841/10000000000) := cos_encl2 _ (6613/2048) (isub (-398793029/400000000) (-9953396841/10000000000) (imul_py (-2490455171/2500000000) (-4980700941/5000000000) pt156.1 hd2.1 (by norm_num)) (imul_nx (-8005041/10000000000) (8005041/10000000000) pt156.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-781617409/10000000000) := sin_encl2 _ (6613/2048) (iadd (-241086377/2500000000) (-781617409/10000000000) (imul_py (-87299981/1000000000) (-872963107/10000000000) pt156.2 hd2.1 (by norm_num)) (imul_nx (-45672849/5000000000) (45672849/5000000000) pt156.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953396841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-781617409/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3339063617/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3297650751/5000000000) := imul_px (-3339063617/5000000000) (-3297650751/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-40371957/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-517913889/10000000000) := imul_px (-40371957/625000000) (-517913889/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1660936383/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1702349249/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-40371957/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-517913889/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp134 rp135 h1 h2
  have hx3r : (7711708960299255971/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (7711708960299255971/512000000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2616783/1048576) (2647601/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5141/2048) (15409/1048576) (by norm_num) hx3
  have hc3r : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399238719/500000000) := cos_encl2 _ (5141/2048) (isub (-8159115381/10000000000) (-399238719/500000000) (imul_py (-1614476137/2000000000) (-2017877269/2500000000) pt157.1 hd3.1 (by norm_num)) (imul_px (-10841837/1250000000) (10841837/1250000000) pt157.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6020884731/10000000000) := sin_encl2 _ (5141/2048) (iadd (1156599493/2000000000) (6020884731/10000000000) (imul_nn (1475405613/2500000000) (184445617/312500000) pt157.2 hd3.1 (by norm_num)) (imul_nx (-118624987/10000000000) (118624987/10000000000) pt157.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-399238719/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6020884731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2161610567/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2079417983/5000000000) := imul_px (-2161610567/5000000000) (-2079417983/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (753012443/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (797562447/2500000000) := imul_nn (753012443/2500000000) (797562447/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-62584273/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-188534367/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (118304923/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2672335899/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp136 rp137 h1 h2
  have hx4r : (9731093267874525681/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (9731093267874525681/512000000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (41021/262144) (50627/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (179/1024) (4803/262144) (by norm_num) hx4
  have hc4r : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (617466881/625000000) := cos_encl2 _ (179/1024) (isub (9814087519/10000000000) (617466881/625000000) (imul_nn (4922976179/5000000000) (9847605257/10000000000) pt158.1 hd4.1 (by norm_num)) (imul_px (-31864839/10000000000) (31864839/10000000000) pt158.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (239948223/1250000000) := sin_encl2 _ (179/1024) (iadd (1558438399/10000000000) (239948223/1250000000) (imul_nn (869433067/5000000000) (1739158049/10000000000) pt158.2 hd4.1 (by norm_num)) (imul_px (-36085547/2000000000) (36085547/2000000000) pt158.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (617466881/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (239948223/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2154500831/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (110817379/250000000) := imul_nn (2154500831/5000000000) (110817379/250000000) hp4 hc4 (by norm_num)
  have hi4 : (85531559/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (861274799/10000000000) := imul_nn (85531559/1250000000) (861274799/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1653826647/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (919639423/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (762587733/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1766805349/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp138 rp139 h1 h2
  have hx5r : (22594898852649231513/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (22594898852649231513/1024000000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3371609/1048576) (3416487/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6629/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1241508811/1250000000) := cos_encl2 _ (6629/2048) (isub (-9975043057/10000000000) (-1241508811/1250000000) (imul_py (-9954696433/10000000000) (-1244052139/1250000000) pt159.1 hd5.1 (by norm_num)) (imul_nx (-79479/39062500) (79479/39062500) pt159.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-46097243/625000000) := sin_encl2 _ (6629/2048) (iadd (-1163824607/10000000000) (-46097243/625000000) (imul_py (-9507991/100000000) (-190116279/2000000000) pt159.2 hd5.1 (by norm_num)) (imul_nx (-213025507/10000000000) (213025507/10000000000) pt159.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1241508811/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-46097243/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3933896571/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-954918217/2500000000) := imul_px (-3933896571/10000000000) (-954918217/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-229491021/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-56729807/2000000000) := imul_px (-229491021/5000000000) (-56729807/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-626243277/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-17639397/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (259136889/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3249961663/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp140 rp141 h1 h2
  have hx6r : (25154511188479551719/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (25154511188479551719/1024000000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5993025/1048576) (6043071/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5877/1024) (25023/1048576) (by norm_num) hx6
  have hc6r : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1085040417/1250000000) := cos_encl2 _ (5877/1024) (isub (8430896291/10000000000) (1085040417/1250000000) (imul_nn (1069298947/1250000000) (8556828051/10000000000) pt160.1 hd6.1 (by norm_num)) (imul_nx (-24699057/2000000000) (24699057/2000000000) pt160.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4969334737/10000000000) := sin_encl2 _ (5877/1024) (iadd (-5379205009/10000000000) (-4969334737/10000000000) (imul_py (-64687583/125000000) (-2586766553/5000000000) pt160.2 hd6.1 (by norm_num)) (imul_px (-204198369/10000000000) (204198369/10000000000) pt160.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1085040417/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4969334737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (727421779/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1540413671/5000000000) := imul_nn (727421779/2500000000) (1540413671/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-190919177/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-857513173/5000000000) := imul_px (-190919177/1000000000) (-857513173/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2283443839/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1469856083/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4263607/62500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1534935317/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp142 rp143 h1 h2
  have hx7r : (27318632582574426781/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (27318632582574426781/1024000000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1620687/1048576) (1674545/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1609/1024) (26929/1048576) (by norm_num) hx7
  have hc7r : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (50377839/2000000000) := cos_encl2 _ (1609/1024) (isub (-261742283/10000000000) (50377839/2000000000) (imul_py (-4927357/10000000000) (-4925731/10000000000) pt161.1 hd7.1 (by norm_num)) (imul_px (-128407463/5000000000) (128407463/5000000000) pt161.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000125329/10000000000) := sin_encl2 _ (1609/1024) (iadd (2499143637/2500000000) (10000125329/10000000000) (imul_nn (999670109/1000000000) (9999998787/10000000000) pt161.2 hd7.1 (by norm_num)) (imul_nx (-63271/5000000000) (63271/5000000000) pt161.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (50377839/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10000125329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-84977079/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (40889091/5000000000) := imul_px (-84977079/10000000000) (40889091/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (629657039/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (649326833/2000000000) := imul_nn (629657039/2000000000) (649326833/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (54961669/250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (755372587/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (766092463/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2390784741/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp144 rp145 h1 h2
  have hx8r : (29193279803630091139/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (29193279803630091139/1024000000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1770163/524288) (1798989/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6971/2048) (14413/524288) (by norm_num) hx8
  have hc8r : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1916653649/2000000000) := cos_encl2 _ (6971/2048) (isub (-304045027/312500000) (-1916653649/2000000000) (imul_py (-9658179309/10000000000) (-48272649/50000000) pt162.1 hd8.1 (by norm_num)) (imul_nx (-14252311/2000000000) (14252311/2000000000) pt162.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1162862501/5000000000) := sin_encl2 _ (6971/2048) (iadd (-357215389/1250000000) (-1162862501/5000000000) (imul_py (-1296106907/5000000000) (-25912343/100000000) pt162.2 hd8.1 (by norm_num)) (imul_nx (-132754649/5000000000) (132754649/5000000000) pt162.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1916653649/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1162862501/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2924079491/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1394035127/5000000000) := imul_px (-2924079491/10000000000) (-1394035127/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-429429073/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-676625607/10000000000) := imul_px (-429429073/5000000000) (-676625607/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-725612731/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (116710047/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2971604169/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (32839551/80000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp146 rp147 h1 h2
  have hx9r : (7711708960302513019/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15453080452411901663/512000000000000000) := imul_nn (7711708960302513019/256000000000000000) (15453080452411901663/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5233419/1048576) (5294325/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10281/2048) (30453/1048576) (by norm_num) hx9
  have hc9r : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3304800949/10000000000) := cos_encl2 _ (10281/2048) (isub (42967931/156250000) (3304800949/10000000000) (imul_nn (302673577/1000000000) (3028012763/10000000000) pt163.1 hd9.1 (by norm_num)) (imul_nx (-138394093/5000000000) (138394093/5000000000) pt163.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1887715521/2000000000) := sin_encl2 _ (10281/2048) (iadd (-4809238727/5000000000) (-1887715521/2000000000) (imul_py (-595658573/625000000) (-9526517891/10000000000) pt163.2 hd9.1 (by norm_num)) (imul_px (-43970143/5000000000) (43970143/5000000000) pt163.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3304800949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1887715521/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (373003287/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (463921047/5000000000) := imul_nn (373003287/5000000000) (463921047/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-540088701/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2560500057/10000000000) := imul_px (-540088701/2000000000) (-2560500057/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (20393843/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (290315547/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (33895083/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (772221909/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp148 rp149 h1 h2
  have hx10r : (3232599212053027129/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8097040479516699477/256000000000000000) := imul_nn (3232599212053027129/102400000000000000) (8097040479516699477/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159477/1048576) (223499/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (187/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9889157851/10000000000) := cos_encl2 _ (187/1024) (isub (1954739043/2000000000) (9889157851/10000000000) (imul_nn (9829135367/10000000000) (9833717699/10000000000) pt164.1 hd10.1 (by norm_num)) (imul_px (-6930019/1250000000) (6930019/1250000000) pt164.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (264530377/1250000000) := sin_encl2 _ (187/1024) (iadd (757493979/5000000000) (264530377/1250000000) (imul_nn (907596183/5000000000) (113502413/625000000) pt164.2 hd10.1 (by norm_num)) (imul_px (-37525551/1250000000) (37525551/1250000000) pt164.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9889157851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (264530377/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1245313059/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (653092307/2500000000) := imul_nn (1245313059/5000000000) (653092307/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (386063663/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (559037303/10000000000) := imul_nn (386063663/10000000000) (559037303/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2511019961/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (471703927/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (657224327/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2103481121/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp150 rp151 h1 h2
  have hx11r : (16832025867401587963/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16864397453597216679/512000000000000000) := imul_nn (16832025867401587963/512000000000000000) (16864397453597216679/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1529965/1048576) (1596307/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3053/2048) (33171/1048576) (by norm_num) hx11
  have hc11r : (484151367/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115210973/10000000000) := cos_encl2 _ (3053/2048) (isub (484151367/10000000000) (1115210973/10000000000) (imul_nn (799481053/10000000000) (799881287/10000000000) pt165.1 hd11.1 (by norm_num)) (imul_px (-157664843/5000000000) (157664843/5000000000) pt165.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (993766683/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9993261873/10000000000) := sin_encl2 _ (3053/2048) (iadd (993766683/1000000000) (9993261873/10000000000) (imul_nn (498148527/500000000) (9967958163/10000000000) pt165.2 hd11.1 (by norm_num)) (imul_px (-2530371/1000000000) (2530371/1000000000) pt165.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (484151367/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1115210973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (993766683/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9993261873/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (58294023/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (278806001/10000000000) := imul_nn (58294023/5000000000) (278806001/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (598270109/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (499668931/2000000000) := imul_nn (598270109/2500000000) (499668931/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (2627608007/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4052437417/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3050304763/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (287614111/625000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp152 rp153 h1 h2
  have hx12r : (34885604456360577457/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17476348467965284469/512000000000000000) := imul_nn (34885604456360577457/1024000000000000000) (17476348467965284469/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1390185/524288) (1424791/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (2749/1024) (17303/524288) (by norm_num) hx12
  have hc12r : (-4559669413/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8823183131/10000000000) := cos_encl2 _ (2749/1024) (isub (-4559669413/5000000000) (-8823183131/10000000000) (imul_py (-8973704493/10000000000) (-1121102183/1250000000) pt166.1 hd12.1 (by norm_num)) (imul_px (-145634333/10000000000) (145634333/10000000000) pt166.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4114219011/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (941787579/2000000000) := sin_encl2 _ (2749/1024) (iadd (4114219011/10000000000) (941787579/2000000000) (imul_nn (882075373/2000000000) (4412780041/10000000000) pt166.2 hd12.1 (by norm_num)) (imul_nx (-148078927/5000000000) (148078927/5000000000) pt166.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4559669413/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8823183131/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4114219011/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (941787579/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-433602699/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-31526897/156250000) := imul_px (-433602699/2000000000) (-31526897/156250000) hp12 hc12 (by norm_num)
  have hi12 : (470428169/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (55974677/500000000) := imul_nn (470428169/5000000000) (55974677/500000000) hp12 hs12 (by norm_num)
  have hS12 : (28724657/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2034716009/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3991161101/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1430329829/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp154 rp155 h1 h2
  have hx13r : (36009324029389349361/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1803928883103327019/51200000000000000) := imul_nn (36009324029389349361/1024000000000000000) (1803928883103327019/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (982867/262144) (1000621/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (1937/512) (8877/262144) (by norm_num) hx13
  have hc13r : (-8213995381/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1951017583/2500000000) := cos_encl2 _ (1937/512) (isub (-8213995381/10000000000) (-1951017583/2500000000) (imul_py (-100141619/125000000) (-8006736193/10000000000) pt167.1 hd13.1 (by norm_num)) (imul_nx (-202665861/10000000000) (202665861/10000000000) pt167.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6256152381/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1427536137/2500000000) := sin_encl2 _ (1937/512) (iadd (-6256152381/10000000000) (-1427536137/2500000000) (imul_py (-5984864187/10000000000) (-2990716371/5000000000) pt167.2 hd13.1 (by norm_num)) (imul_nx (-135644097/5000000000) (135644097/5000000000) pt167.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8213995381/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1951017583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6256152381/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1427536137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-58264801/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1701833387/10000000000) := imul_px (-58264801/312500000) (-1701833387/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-710033949/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1245211053/10000000000) := imul_px (-710033949/5000000000) (-1245211053/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-17560989/125000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (166441311/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2571093203/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4476108263/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp175 rp176 h1 h2
  have hx14r : (463121573130692981/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2320061274898799627/64000000000000000) := imul_nn (463121573130692981/12800000000000000) (2320061274898799627/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (4996929/1048576) (5070015/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (9831/2048) (36543/1048576) (by norm_num) hx14
  have hc14r : (33138719/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1225063867/10000000000) := cos_encl2 _ (9831/2048) (isub (33138719/625000000) (1225063867/10000000000) (imul_nn (877375123/10000000000) (109738531/1250000000) pt168.1 hd14.1 (by norm_num)) (imul_nx (-347155619/10000000000) (347155619/10000000000) pt168.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4995992263/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9924744899/10000000000) := sin_encl2 _ (9831/2048) (iadd (-4995992263/5000000000) (-9924744899/10000000000) (imul_py (-9961389317/10000000000) (-2488835027/2500000000) pt168.2 hd14.1 (by norm_num)) (imul_px (-30595209/10000000000) (30595209/10000000000) pt168.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (33138719/625000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1225063867/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4995992263/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9924744899/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (110647551/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (266411999/10000000000) := imul_nn (110647551/10000000000) (266411999/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1086467669/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-414224189/2000000000) := imul_px (-1086467669/5000000000) (-414224189/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1294231569/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (599294621/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (79631573/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1202493659/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-252827419/10000000000) (68250493/1250000000) hM hS14 (by norm_num)
  have e2 := imul_nn (682341097/1250000000) (33035694937/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (774532857/5000000000) (1864883993/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (6754967071/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (37311466867/10000000000) := iadd (6754967071/10000000000) (37311466867/10000000000) (iadd (5205901357/10000000000) (33581698881/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8888994751/5000000000) (4116053779/5000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-40584161/400000000) (-10109477/625000000) hM hI14 (by norm_num)
  have f3 := icmul (-7605273683/2500000000) (-2899569323/1000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (17780399/15625000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (7933561263/2000000000) := isub (17780399/15625000) (7933561263/2000000000) (isub (-1761623787/1000000000) (9246711583/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-112392563/10000000000) (-44950567/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-14924076399/5000000000) (-7098746813/2500000000) hT hi14 (by norm_num)
  have hY := iadd (-29960545361/10000000000) (-28439937819/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (758486801/5000000000) (731904527/2000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (841392883/10000000000) (114588387/1250000000) hM hi14 (by norm_num)
  have hYI := isub (300133253/5000000000) (352266219/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-188937198639/1000000000) (-1881978921889/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (5355453491/2500000000) (5151123047/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-2013405471/400000000) (-10411817937/5000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-111930573/200000000) (-2218358379/5000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-2237266617/400000000) (-3157544079/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1896217/80000000) (137232099/2000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (389780596317/10000000000) (205274157793/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-410311288461/10000000000) (-194547217911/5000000000) g3 g4 (by norm_num)
  have hPR2 : (103210047/50000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (52141380307/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3764030693/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (18525817377/5000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (103210047/50000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3764030693/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (37/64) (19/32) (7033/512) (3648505/16777216) (103210047/50000000) (3764030693/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (14039/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (14039/1024) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp177 rp178 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4865546633946774263/512000000000000000) := imul_nn (1214047286749113021/128000000000000000) (4865546633946774263/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3357077/1048576) (3376747/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (411/128) (9835/1048576) (by norm_num) hx2
  have hc2r : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246128547/1250000000) := cos_encl2 _ (411/128) (isub (-1996493001/2000000000) (-1246128547/1250000000) (imul_py (-1995193219/2000000000) (-4987763643/5000000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-649891/1000000000) (649891/1000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-149823477/2500000000) := sin_encl2 _ (411/128) (iadd (-786461279/10000000000) (-149823477/2500000000) (imul_py (-692892833/10000000000) (-346431177/5000000000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-46784223/5000000000) (46784223/5000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1246128547/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-149823477/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1653641393/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-130690063/200000000) := imul_px (-1653641393/2500000000) (-130690063/200000000) hp2 hc2 (by norm_num)
  have hi2 : (-521123761/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-392825437/10000000000) := imul_px (-521123761/10000000000) (-392825437/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (846358607/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (69309937/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-521123761/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-392825437/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp179 rp180 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15423417920624076961/1024000000000000000) := imul_nn (1924219423600562267/128000000000000000) (15423417920624076961/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2586155/1048576) (2616789/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5081/2048) (15317/1048576) (by norm_num) hx3
  have hc3r : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1951386813/2500000000) := cos_encl2 _ (5081/2048) (isub (-1996414389/2500000000) (-1951386813/2500000000) (imul_py (-1974005903/2500000000) (-1973795299/2500000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-11204243/1250000000) (11204243/1250000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6251529257/10000000000) := sin_encl2 _ (5081/2048) (iadd (6020193377/10000000000) (6251529257/10000000000) (imul_nn (3067766993/5000000000) (767023581/1250000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-115340609/10000000000) (115340609/10000000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1951386813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6251529257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2079649173/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-799258859/2000000000) := imul_px (-2079649173/5000000000) (-799258859/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1541113241/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1628042219/5000000000) := imul_nn (1541113241/5000000000) (1628042219/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-386931959/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-106159489/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2561102721/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2863259001/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp181 rp182 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (973109326788731521/51200000000000000) := imul_nn (2428094573499854937/128000000000000000) (973109326788731521/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31425/262144) (41023/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (283/2048) (4799/262144) (by norm_num) hx4
  have hc4r : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (620618423/625000000) := cos_encl2 _ (283/2048) (isub (9877802113/10000000000) (620618423/625000000) (imul_nn (1980603717/2000000000) (1238084787/1250000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-3152059/1250000000) (3152059/1250000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1558764803/10000000000) := sin_encl2 _ (283/2048) (iadd (5979447/50000000) (1558764803/10000000000) (imul_nn (1377211693/10000000000) (137744251/1000000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-181322293/10000000000) (181322293/10000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (620618423/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1558764803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4244043687/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (544981411/1250000000) := imul_nn (4244043687/10000000000) (544981411/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (10276389/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (547517/8000000) := imul_nn (10276389/200000000) (547517/8000000) hp4 hs4 (by norm_num)
  have hS4 : (3470179769/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3829053843/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3074922171/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3547655251/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp183 rp184 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2259489885267482461/102400000000000000) := imul_nn (5637861007253384001/256000000000000000) (2259489885267482461/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3327019/1048576) (3371989/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3271/1024) (22485/1048576) (by norm_num) hx5
  have hc5r : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246561671/1250000000) := cos_encl2 _ (3271/1024) (isub (-1249674831/1250000000) (-1246561671/1250000000) (imul_py (-1997218791/2000000000) (-9983798061/10000000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-11304693/10000000000) (11304693/10000000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889557/156250000) := sin_encl2 _ (3271/1024) (iadd (-741323811/10000000000) (-4889557/156250000) (imul_py (-527188333/10000000000) (-263533563/5000000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-107067739/5000000000) (107067739/5000000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1246561671/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4889557/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1922399867/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3739975083/10000000000) := imul_px (-1922399867/5000000000) (-3739975083/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-71274581/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-11735847/1000000000) := imul_px (-71274581/2500000000) (-11735847/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-74923993/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2226969/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2789823847/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3430296781/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp185 rp186 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5030902237701031771/204800000000000000) := imul_nn (6276533420702604863/256000000000000000) (5030902237701031771/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2971743/524288) (2996641/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11657/2048) (12449/524288) (by norm_num) hx6
  have hc6r : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8434578667/10000000000) := cos_encl2 _ (11657/2048) (isub (2041879477/2500000000) (8434578667/10000000000) (imul_nn (4149939039/5000000000) (8302218497/10000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-13236017/1000000000) (13236017/1000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343906759/2500000000) := sin_encl2 _ (11657/2048) (iadd (-1442865973/2500000000) (-1343906759/2500000000) (imul_py (-2787165587/5000000000) (-2786379877/5000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-98566359/5000000000) (98566359/5000000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8434578667/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1343906759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (685242011/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2910960499/10000000000) := imul_nn (685242011/2500000000) (2910960499/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1991860421/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1804026889/10000000000) := imul_px (-1991860421/10000000000) (-1804026889/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2366348079/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3000039259/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (398981713/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (406567473/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp187 rp188 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6829658145650011989/256000000000000000) := imul_nn (6816523252137489637/256000000000000000) (6829658145650011989/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1566887/1048576) (1620825/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3113/2048) (26969/1048576) (by norm_num) hx7
  have hc7r : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30576589/400000000) := cos_encl2 _ (3113/2048) (isub (250516979/10000000000) (30576589/400000000) (imul_nn (101476383/2000000000) (507549789/10000000000) pt108.1 hd7.1 (by norm_num)) (imul_px (-32108117/1250000000) (32108117/1250000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000033071/2000000000) := sin_encl2 _ (3113/2048) (iadd (2492688529/2500000000) (2000033071/2000000000) (imul_nn (2495952029/2500000000) (1997422271/2000000000) pt108.2 hd7.1 (by norm_num)) (imul_px (-6527/5000000) (6527/5000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (30576589/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2000033071/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (76534169/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (240742249/10000000000) := imul_nn (76534169/10000000000) (240742249/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3046114419/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (787354763/2500000000) := imul_nn (3046114419/10000000000) (787354763/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (305360281/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (810195377/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (768815569/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (298480559/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp189 rp190 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29193279803655726353/1024000000000000000) := imul_nn (7284283720501190203/256000000000000000) (29193279803655726353/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482833/1048576) (3540783/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6859/2048) (28975/1048576) (by norm_num) hx8
  have hc8r : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1215595071/1250000000) := cos_encl2 _ (6859/2048) (isub (-9842366479/10000000000) (-1215595071/1250000000) (imul_py (-4892715741/5000000000) (-1956339113/2000000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-56934997/10000000000) (56934997/10000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-894617689/5000000000) := sin_encl2 _ (6859/2048) (iadd (-116540903/500000000) (-894617689/5000000000) (imul_py (-2060420037/10000000000) (-2059633401/10000000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-270398023/10000000000) (270398023/10000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1215595071/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-894617689/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2863452909/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1369393509/5000000000) := imul_px (-2863452909/10000000000) (-1369393509/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-678108031/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-62987857/1250000000) := imul_px (-678108031/10000000000) (-62987857/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-420570661/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (50199449/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1582984907/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (533973261/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp191 rp192 h1 h2
  have hx9r : (1924219423601374963/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30846835841235701329/1024000000000000000) := imul_nn (1924219423601374963/64000000000000000) (30846835841235701329/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5172311/1048576) (5233577/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5081/1024) (30633/1048576) (by norm_num) hx9
  have hc9r : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (688132307/2500000000) := cos_encl2 _ (5081/1024) (isub (2185292549/10000000000) (688132307/2500000000) (imul_nn (2468384001/10000000000) (154339861/625000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-70772863/2500000000) (70772863/2500000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1201752633/1250000000) := sin_encl2 _ (5081/1024) (iadd (-9762440013/10000000000) (-1201752633/1250000000) (imul_py (-9690298091/10000000000) (-4843081493/5000000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-36070961/5000000000) (36070961/5000000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (688132307/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1201752633/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (286409791/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (23334617/312500000) := imul_nn (286409791/5000000000) (23334617/312500000) hp9 hc9 (by norm_num)
  have hi9 : (-529672091/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-78752321/312500000) := imul_px (-529672091/2000000000) (-78752321/312500000) hp9 hs9 (by norm_num)
  have hS9 : (152248921/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (624351117/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (517609359/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (218963977/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp193 rp194 h1 h2
  have hx10r : (806595558075486433/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16162996060277967291/512000000000000000) := imul_nn (806595558075486433/25600000000000000) (16162996060277967291/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (96163/1048576) (159837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (125/1024) (31837/1048576) (by norm_num) hx10
  have hc10r : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992511567/2000000000) := cos_encl2 _ (125/1024) (isub (4942020251/5000000000) (1992511567/2000000000) (imul_nn (992101167/1000000000) (9925586667/10000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-1155349/312500000) (1155349/312500000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519035679/10000000000) := sin_encl2 _ (125/1024) (iadd (457875263/5000000000) (1519035679/10000000000) (imul_nn (1217112471/10000000000) (608836867/5000000000) pt117.2 hd10.1 (by norm_num)) (imul_px (-60272389/2000000000) (60272389/2000000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1992511567/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519035679/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1214868557/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (126937843/500000000) := imul_nn (1214868557/5000000000) (126937843/500000000) hp10 hc10 (by norm_num)
  have hi10 : (225113711/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (77419119/2000000000) := imul_nn (225113711/10000000000) (77419119/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (516397207/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1893729547/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (74272307/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2138807411/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp195 rp196 h1 h2
  have hx11r : (4199913570304705651/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33664051734828853257/1024000000000000000) := imul_nn (4199913570304705651/128000000000000000) (33664051734828853257/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1463701/1048576) (1530475/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (731/512) (33387/1048576) (by norm_num) hx11
  have hc11r : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (870447479/5000000000) := cos_encl2 _ (731/512) (isub (277467829/2500000000) (870447479/5000000000) (imul_nn (1425021779/10000000000) (285148899/2000000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-315150463/10000000000) (315150463/10000000000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (397729479/400000000) := sin_encl2 _ (731/512) (iadd (9847427391/10000000000) (397729479/400000000) (imul_nn (9892823559/10000000000) (9897840807/10000000000) pt120.2 hd11.1 (by norm_num)) (imul_px (-5674521/1250000000) (5674521/1250000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (870447479/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (397729479/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (64359651/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (209611919/5000000000) := imul_nn (64359651/2500000000) (209611919/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2284145853/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1197212371/5000000000) := imul_nn (2284145853/10000000000) (1197212371/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2839424639/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1051670733/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3026868923/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4533232153/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp197 rp198 h1 h2
  have hx12r : (8704627994204081689/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34885604456386268827/1024000000000000000) := imul_nn (8704627994204081689/256000000000000000) (34885604456386268827/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (169491/65536) (173805/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (1341/512) (2157/65536) (by norm_num) hx12
  have hc12r : (-1766044229/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-849704917/1000000000) := cos_encl2 _ (1341/512) (isub (-1766044229/2000000000) (-849704917/1000000000) (imul_py (-4332991039/5000000000) (-8661288237/10000000000) pt123.1 hd12.1 (by norm_num)) (imul_px (-164239067/10000000000) (164239067/10000000000) pt123.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (940427501/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2637645433/5000000000) := sin_encl2 _ (1341/512) (iadd (940427501/2000000000) (2637645433/5000000000) (imul_nn (623420347/1250000000) (998013119/2000000000) pt123.2 hd12.1 (by norm_num)) (imul_nx (-285225271/10000000000) (285225271/10000000000) pt123.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1766044229/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-849704917/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (940427501/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2637645433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1009666761/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-373827973/2000000000) := imul_px (-1009666761/5000000000) (-373827973/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (1034353513/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (603188273/5000000000) := imul_nn (1034353513/10000000000) (603188273/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (820091117/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2337543067/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1015305609/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5739608699/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-949626871/10000000000) (-80087023/2500000000) hM hS12 (by norm_num)
  have e2 := imul_nn (27786058971/5000000000) (3934490553/500000000) hT hI12 (by norm_num)
  have e3 := icmul (-3029000283/1250000000) (-1121483919/500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (30390488807/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (13984946147/2500000000) := iadd (30390488807/10000000000) (13984946147/2500000000) (iadd (54622491071/10000000000) (9796182871/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11221793683/10000000000) (32047624139/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-1165858017/5000000000) (-793207507/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (3103060539/2500000000) (1809564819/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-333661971/2000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (21967098017/10000000000) := isub (-333661971/2000000000) (21967098017/10000000000) (isub (12808208697/10000000000) (34379340173/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (730132759/10000000000) (205088561/2500000000) hM hr12 (by norm_num)
  have u2 := imul_nn (2830734653/2000000000) (8269687661/5000000000) hT hi12 (by norm_num)
  have hY := iadd (1860475753/1250000000) (8679864783/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-27684983707/10000000000) (-12788275287/5000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-61261309/1250000000) (-404044341/10000000000) hM hi12 (by norm_num)
  have hYI := isub (-13640469683/5000000000) (-12543230051/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-235263234377/1250000000) (-1874726715087/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (25656738281/10000000000) (29990539551/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (175206321957/5000000000) (190029974269/5000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (2653813737/10000000000) (14132767/39062500) hwi hi12 (by norm_num)
  have hZ := iadd (353066457651/10000000000) (38367793689/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3028045093/5000000000) (-149862601/312500000) hwi hr12 (by norm_num)
  have g4 := imul_py (-227052838471/10000000000) (-96956508183/5000000000) hw hi12 (by norm_num)
  have hZI := isub (9392846309/500000000) (222257235239/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3020309303/1250000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (25581155847/5000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (12179482183/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (37151020723/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3020309303/1250000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (12179482183/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (19/32) (39/64) (14039/1024) (3836687/16777216) (3020309303/1250000000) (12179482183/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (14039/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (14039/1024) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp199 rp200 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4865546633946774263/512000000000000000) := imul_nn (1214047286749113021/128000000000000000) (4865546633946774263/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3357077/1048576) (3376747/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (411/128) (9835/1048576) (by norm_num) hx2
  have hc2r : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246128547/1250000000) := cos_encl2 _ (411/128) (isub (-1996493001/2000000000) (-1246128547/1250000000) (imul_py (-1995193219/2000000000) (-4987763643/5000000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-649891/1000000000) (649891/1000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-149823477/2500000000) := sin_encl2 _ (411/128) (iadd (-786461279/10000000000) (-149823477/2500000000) (imul_py (-692892833/10000000000) (-346431177/5000000000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-46784223/5000000000) (46784223/5000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1246128547/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-149823477/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3271656787/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6464113577/10000000000) := imul_px (-3271656787/5000000000) (-6464113577/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-32219389/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-388593927/10000000000) := imul_px (-32219389/625000000) (-388593927/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1728343213/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3535886423/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-32219389/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-388593927/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp201 rp202 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15423417920624076961/1024000000000000000) := imul_nn (1924219423600562267/128000000000000000) (15423417920624076961/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2586155/1048576) (2616789/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5081/2048) (15317/1048576) (by norm_num) hx3
  have hc3r : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1951386813/2500000000) := cos_encl2 _ (5081/2048) (isub (-1996414389/2500000000) (-1951386813/2500000000) (imul_py (-1974005903/2500000000) (-1973795299/2500000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-11204243/1250000000) (11204243/1250000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6251529257/10000000000) := sin_encl2 _ (5081/2048) (iadd (6020193377/10000000000) (6251529257/10000000000) (imul_nn (3067766993/5000000000) (767023581/1250000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-115340609/10000000000) (115340609/10000000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1951386813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6251529257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-817701957/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-785655971/2000000000) := imul_px (-817701957/2000000000) (-785655971/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (3029768907/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (400083499/1250000000) := imul_nn (3029768907/10000000000) (400083499/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-631823359/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-49049179/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2514258683/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (562414813/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp203 rp204 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (973109326788731521/51200000000000000) := imul_nn (2428094573499854937/128000000000000000) (973109326788731521/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31425/262144) (41023/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (283/2048) (4799/262144) (by norm_num) hx4
  have hc4r : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (620618423/625000000) := cos_encl2 _ (283/2048) (isub (9877802113/10000000000) (620618423/625000000) (imul_nn (1980603717/2000000000) (1238084787/1250000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-3152059/1250000000) (3152059/1250000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1558764803/10000000000) := sin_encl2 _ (283/2048) (iadd (5979447/50000000) (1558764803/10000000000) (imul_nn (1377211693/10000000000) (137744251/1000000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-181322293/10000000000) (181322293/10000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (620618423/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1558764803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2076551391/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4266428499/10000000000) := imul_nn (2076551391/5000000000) (4266428499/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (502809383/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (669731023/10000000000) := imul_nn (502809383/10000000000) (669731023/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3521279423/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3874035067/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1508534033/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (108806409/312500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp205 rp206 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2259489885267482461/102400000000000000) := imul_nn (5637861007253384001/256000000000000000) (2259489885267482461/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3327019/1048576) (3371989/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3271/1024) (22485/1048576) (by norm_num) hx5
  have hc5r : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246561671/1250000000) := cos_encl2 _ (3271/1024) (isub (-1249674831/1250000000) (-1246561671/1250000000) (imul_py (-1997218791/2000000000) (-9983798061/10000000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-11304693/10000000000) (11304693/10000000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889557/156250000) := sin_encl2 _ (3271/1024) (iadd (-741323811/10000000000) (-4889557/156250000) (imul_py (-527188333/10000000000) (-263533563/5000000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-107067739/5000000000) (107067739/5000000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1246561671/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4889557/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-937329567/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1823548609/5000000000) := imul_px (-937329567/2500000000) (-1823548609/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-278018213/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-114444011/10000000000) := imul_px (-278018213/10000000000) (-114444011/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-45607769/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (226937849/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2739049853/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3367361077/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp207 rp208 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5030902237701031771/204800000000000000) := imul_nn (6276533420702604863/256000000000000000) (5030902237701031771/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2971743/524288) (2996641/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11657/2048) (12449/524288) (by norm_num) hx6
  have hc6r : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8434578667/10000000000) := cos_encl2 _ (11657/2048) (isub (2041879477/2500000000) (8434578667/10000000000) (imul_nn (4149939039/5000000000) (8302218497/10000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-13236017/1000000000) (13236017/1000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343906759/2500000000) := sin_encl2 _ (11657/2048) (iadd (-1442865973/2500000000) (-1343906759/2500000000) (imul_py (-2787165587/5000000000) (-2786379877/5000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-98566359/5000000000) (98566359/5000000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8434578667/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1343906759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1332647729/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2830594483/10000000000) := imul_nn (1332647729/5000000000) (2830594483/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1936868989/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-877110677/5000000000) := imul_px (-1936868989/10000000000) (-877110677/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2437256613/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (764383083/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (3133519/39062500) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1613139723/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp209 rp210 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6829658145650011989/256000000000000000) := imul_nn (6816523252137489637/256000000000000000) (6829658145650011989/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1566887/1048576) (1620825/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3113/2048) (26969/1048576) (by norm_num) hx7
  have hc7r : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30576589/400000000) := cos_encl2 _ (3113/2048) (isub (250516979/10000000000) (30576589/400000000) (imul_nn (101476383/2000000000) (507549789/10000000000) pt108.1 hd7.1 (by norm_num)) (imul_px (-32108117/1250000000) (32108117/1250000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000033071/2000000000) := sin_encl2 _ (3113/2048) (iadd (2492688529/2500000000) (2000033071/2000000000) (imul_nn (2495952029/2500000000) (1997422271/2000000000) pt108.2 hd7.1 (by norm_num)) (imul_px (-6527/5000000) (6527/5000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (30576589/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2000033071/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (7424217/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (116766343/5000000000) := imul_nn (7424217/1000000000) (116766343/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1477445623/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3055102679/10000000000) := imul_nn (1477445623/5000000000) (3055102679/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2511498783/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1645532509/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (375707211/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2334121201/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp211 rp212 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29193279803655726353/1024000000000000000) := imul_nn (7284283720501190203/256000000000000000) (29193279803655726353/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482833/1048576) (3540783/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6859/2048) (28975/1048576) (by norm_num) hx8
  have hc8r : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1215595071/1250000000) := cos_encl2 _ (6859/2048) (isub (-9842366479/10000000000) (-1215595071/1250000000) (imul_py (-4892715741/5000000000) (-1956339113/2000000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-56934997/10000000000) (56934997/10000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-894617689/5000000000) := sin_encl2 _ (6859/2048) (iadd (-116540903/500000000) (-894617689/5000000000) (imul_py (-2060420037/10000000000) (-2059633401/10000000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-270398023/10000000000) (270398023/10000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1215595071/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-894617689/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1385955669/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1325614971/5000000000) := imul_px (-1385955669/5000000000) (-1325614971/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-10256713/156250000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-487793439/10000000000) := imul_px (-10256713/156250000) (-487793439/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-52082511/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (159958769/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1550321239/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4180448963/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp213 rp214 h1 h2
  have hx9r : (1924219423601374963/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30846835841235701329/1024000000000000000) := imul_nn (1924219423601374963/64000000000000000) (30846835841235701329/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5172311/1048576) (5233577/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5081/1024) (30633/1048576) (by norm_num) hx9
  have hc9r : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (688132307/2500000000) := cos_encl2 _ (5081/1024) (isub (2185292549/10000000000) (688132307/2500000000) (imul_nn (2468384001/10000000000) (154339861/625000000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-70772863/2500000000) (70772863/2500000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1201752633/1250000000) := sin_encl2 _ (5081/1024) (iadd (-9762440013/10000000000) (-1201752633/1250000000) (imul_py (-9690298091/10000000000) (-4843081493/5000000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-36070961/5000000000) (36070961/5000000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (688132307/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1201752633/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (22139499/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (721507259/10000000000) := imul_nn (22139499/400000000) (721507259/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-639745371/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1217512101/5000000000) := imul_px (-639745371/2500000000) (-1217512101/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (7326873/250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (272268467/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (270830497/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1745424761/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp215 rp216 h1 h2
  have hx10r : (806595558075486433/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16162996060277967291/512000000000000000) := imul_nn (806595558075486433/25600000000000000) (16162996060277967291/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (96163/1048576) (159837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (125/1024) (31837/1048576) (by norm_num) hx10
  have hc10r : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992511567/2000000000) := cos_encl2 _ (125/1024) (isub (4942020251/5000000000) (1992511567/2000000000) (imul_nn (992101167/1000000000) (9925586667/10000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-1155349/312500000) (1155349/312500000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519035679/10000000000) := sin_encl2 _ (125/1024) (iadd (457875263/5000000000) (1519035679/10000000000) (imul_nn (1217112471/10000000000) (608836867/5000000000) pt117.2 hd10.1 (by norm_num)) (imul_px (-60272389/2000000000) (60272389/2000000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1992511567/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519035679/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2343873673/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (48980831/200000000) := imul_nn (2343873673/10000000000) (48980831/200000000) hp10 hc10 (by norm_num)
  have hi10 : (108579257/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (373416301/10000000000) := imul_nn (108579257/5000000000) (373416301/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2636948593/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (762076777/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (189704877/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1059420531/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp217 rp218 h1 h2
  have hx11r : (4199913570304705651/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33664051734828853257/1024000000000000000) := imul_nn (4199913570304705651/128000000000000000) (33664051734828853257/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1463701/1048576) (1530475/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (731/512) (33387/1048576) (by norm_num) hx11
  have hc11r : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (870447479/5000000000) := cos_encl2 _ (731/512) (isub (277467829/2500000000) (870447479/5000000000) (imul_nn (1425021779/10000000000) (285148899/2000000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-315150463/10000000000) (315150463/10000000000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (397729479/400000000) := sin_encl2 _ (731/512) (iadd (9847427391/10000000000) (397729479/400000000) (imul_nn (9892823559/10000000000) (9897840807/10000000000) pt120.2 hd11.1 (by norm_num)) (imul_px (-5674521/1250000000) (5674521/1250000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (870447479/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (397729479/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (247971577/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (80761461/2000000000) := imul_nn (247971577/10000000000) (80761461/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1100074427/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2306372191/10000000000) := imul_nn (1100074427/5000000000) (2306372191/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (288492017/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (421419119/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1479484181/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4425213253/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-823084217/5000000000) (-1081845063/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (5061165123/1250000000) (60669500839/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (2727687347/10000000000) (888376071/2000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (41570839897/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (64029536131/10000000000) := iadd (41570839897/10000000000) (64029536131/10000000000) (iadd (776863051/200000000) (1862114243/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (39476075607/10000000000) (57776396599/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-1728598927/10000000000) (-221922627/2000000000) hM hI11 (by norm_num)
  have f3 := icmul (12100818697/5000000000) (25370094101/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (15215594641/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (8825839533/2500000000) := isub (15215594641/10000000000) (8825839533/2500000000) (isub (20292844371/5000000000) (29752497763/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-157737229/10000000000) (-92989341/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (30105943107/10000000000) (15810136323/5000000000) hT hi11 (by norm_num)
  have hY := iadd (14974102939/5000000000) (6305456661/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3393142321/10000000000) (2768091189/5000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-450463319/5000000000) (-41252791/500000000) hM hi11 (by norm_num)
  have hYI := isub (4218198141/10000000000) (804638627/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-58814740479/312500000) (-9373462677/50000000) hm hsq (by norm_num)
  have hwi := imul_nn (1870803833/625000000) (4284362793/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-75999429911/10000000000) (-46487046439/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (3292837527/5000000000) (3952534081/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-69413754857/10000000000) (-38581978277/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (371124941/5000000000) (276809119/2000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-217037890979/5000000000) (-51557532917/1250000000) hw hi11 (by norm_num)
  have hZI := isub (206601256609/5000000000) (435459827553/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1580083529/625000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (24381572739/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7563681101/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (729863943/200000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1580083529/625000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7563681101/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (39/64) (5/8) (14039/1024) (972885/4194304) (1580083529/625000000) (7563681101/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

end RB2_H_c17
end EM

#print axioms EM.RB2_H_c17.tile0
#print axioms EM.RB2_H_c17.tile1
#print axioms EM.RB2_H_c17.tile2
#print axioms EM.RB2_H_c17.tile3
#print axioms EM.RB2_H_c17.tile4
#print axioms EM.RB2_H_c17.tile5
#print axioms EM.RB2_H_c17.tile6
#print axioms EM.RB2_H_c17.tile7
#print axioms EM.RB2_H_c17.tile8
#print axioms EM.RB2_H_c17.tile9
