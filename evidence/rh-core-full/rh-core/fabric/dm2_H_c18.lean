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
namespace RB2_H_c18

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

theorem pt0 : ((-2490455171/2500000000) ≤ Real.cos (6613/2048) ∧ Real.cos (6613/2048) ≤ (-9961820683/10000000000)) ∧ ((-87299981/1000000000) ≤ Real.sin (6613/2048) ∧ Real.sin (6613/2048) ≤ (-872999809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 39 64 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 38 64 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1614476137/2000000000) ≤ Real.cos (5141/2048) ∧ Real.cos (5141/2048) ≤ (-2018095171/2500000000)) ∧ ((5902259743/10000000000) ≤ Real.sin (5141/2048) ∧ Real.sin (5141/2048) ≤ (184445617/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 39 64 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 38 64 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1230950657/1250000000) ≤ Real.cos (179/1024) ∧ Real.cos (179/1024) ≤ (9847605257/10000000000)) ∧ ((54348689/312500000) ≤ Real.sin (179/1024) ∧ Real.sin (179/1024) ≤ (1739158049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 39 64 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 38 64 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9954696433/10000000000) ≤ Real.cos (6629/2048) ∧ Real.cos (6629/2048) ≤ (-622168527/625000000)) ∧ ((-9507991/100000000) ≤ Real.sin (6629/2048) ∧ Real.sin (6629/2048) ≤ (-950799099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 39 64 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 38 64 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((171136561/200000000) ≤ Real.cos (5877/1024) ∧ Real.cos (5877/1024) ≤ (8556828051/10000000000)) ∧ ((-64687583/125000000) ≤ Real.sin (5877/1024) ∧ Real.sin (5877/1024) ≤ (-5175006639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 39 64 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 38 64 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-4927357/10000000000) ≤ Real.cos (1609/1024) ∧ Real.cos (1609/1024) ≤ (-1231839/2500000000)) ∧ ((4999999393/5000000000) ≤ Real.sin (1609/1024) ∧ Real.sin (1609/1024) ≤ (9999998787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 39 64 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 38 64 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-9658179309/10000000000) ≤ Real.cos (6971/2048) ∧ Real.cos (6971/2048) ≤ (-2414544827/2500000000)) ∧ ((-1296106907/5000000000) ≤ Real.sin (6971/2048) ∧ Real.sin (6971/2048) ≤ (-2592213813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 39 64 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 38 64 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1514006381/5000000000) ≤ Real.cos (10281/2048) ∧ Real.cos (10281/2048) ≤ (3028012763/10000000000)) ∧ ((-595658573/625000000) ≤ Real.sin (10281/2048) ∧ Real.sin (10281/2048) ≤ (-9530537167/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 39 64 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 38 64 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((4916858849/5000000000) ≤ Real.cos (187/1024) ∧ Real.cos (187/1024) ≤ (9833717699/10000000000)) ∧ ((1816038607/10000000000) ≤ Real.sin (187/1024) ∧ Real.sin (187/1024) ≤ (113502413/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 39 64 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 38 64 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((399940643/5000000000) ≤ Real.cos (3053/2048) ∧ Real.cos (3053/2048) ≤ (799881287/10000000000)) ∧ ((4983979081/5000000000) ≤ Real.sin (3053/2048) ∧ Real.sin (3053/2048) ≤ (9967958163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 39 64 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 38 64 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-8973704493/10000000000) ≤ Real.cos (2749/1024) ∧ Real.cos (2749/1024) ≤ (-2243426123/2500000000)) ∧ ((110319501/250000000) ≤ Real.sin (2749/1024) ∧ Real.sin (2749/1024) ≤ (4412780041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 39 64 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 38 64 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-100141619/125000000) ≤ Real.cos (1937/512) ∧ Real.cos (1937/512) ≤ (-8011329519/10000000000)) ∧ ((-5984864187/10000000000) ≤ Real.sin (1937/512) ∧ Real.sin (1937/512) ≤ (-2992432093/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (39/64) 39 64 (3514879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 38 64 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp36 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 40 64 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp37 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 39 64 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 40 64 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp39 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 39 64 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp40 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 40 64 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 39 64 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 40 64 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp43 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 39 64 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 40 64 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 39 64 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp46 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 40 64 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 39 64 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 40 64 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 39 64 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 40 64 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 39 64 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 40 64 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 39 64 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 40 64 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 39 64 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 40 64 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((12:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (230661/1048576) :=
  rpow_hi 12 (by norm_num) (39/64) 39 64 (230661/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((-4974477247/5000000000) ≤ Real.cos (6641/2048) ∧ Real.cos (6641/2048) ≤ (-9948954493/10000000000)) ∧ ((-201822149/2000000000) ≤ Real.sin (6641/2048) ∧ Real.sin (6641/2048) ≤ (-126138843/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (37/64) 37 64 (11237943/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 36 64 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt61 : ((-4098657173/5000000000) ≤ Real.cos (5185/2048) ∧ Real.cos (5185/2048) ≤ (-1639462869/2000000000)) ∧ ((2863740453/5000000000) ≤ Real.sin (5185/2048) ∧ Real.sin (5185/2048) ≤ (5727480907/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp62 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (37/64) 37 64 (8889637/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 36 64 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt64 : ((2449093719/2500000000) ≤ Real.cos (207/1024) ∧ Real.cos (207/1024) ≤ (9796374877/10000000000)) ∧ ((250968103/1250000000) ≤ Real.sin (207/1024) ∧ Real.sin (207/1024) ≤ (80309793/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (37/64) 37 64 (7527553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 36 64 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((-4959445983/5000000000) ≤ Real.cos (6695/2048) ∧ Real.cos (6695/2048) ≤ (-1983778393/2000000000)) ∧ ((-1271055537/10000000000) ≤ Real.sin (6695/2048) ∧ Real.sin (6695/2048) ≤ (-79440971/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (37/64) 37 64 (6616491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 36 64 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((873343699/1000000000) ≤ Real.cos (5913/1024) ∧ Real.cos (5913/1024) ≤ (8733436991/10000000000)) ∧ ((-1217761223/2500000000) ≤ Real.sin (5913/1024) ∧ Real.sin (5913/1024) ≤ (-4871044891/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (37/64) 37 64 (2977289/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 36 64 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((-195285089/5000000000) ≤ Real.cos (3297/2048) ∧ Real.cos (3297/2048) ≤ (-390570177/10000000000)) ∧ ((1998473967/2000000000) ≤ Real.sin (3297/2048) ∧ Real.sin (3297/2048) ≤ (2498092459/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (37/64) 37 64 (5446875/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((7:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (5615035/16777216) :=
  rpow_hi 7 (by norm_num) (9/16) 36 64 (5615035/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((-9543765097/10000000000) ≤ Real.cos (7055/2048) ∧ Real.cos (7055/2048) ≤ (-1192970637/1250000000)) ∧ ((-373257363/1250000000) ≤ Real.sin (7055/2048) ∧ Real.sin (7055/2048) ≤ (-2986058903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (37/64) 37 64 (157569/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((8:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1302183/4194304) :=
  rpow_hi 8 (by norm_num) (9/16) 36 64 (1302183/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt79 : ((1719596247/5000000000) ≤ Real.cos (5185/1024) ∧ Real.cos (5185/1024) ≤ (687838499/2000000000)) ∧ ((-9389992279/10000000000) ≤ Real.sin (5185/1024) ∧ Real.sin (5185/1024) ≤ (-4694996139/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (37/64) 37 64 (588787/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((9:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4874821/16777216) :=
  rpow_hi 9 (by norm_num) (9/16) 36 64 (4874821/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt82 : ((9740037263/10000000000) ≤ Real.cos (117/512) ∧ Real.cos (117/512) ≤ (608752329/625000000)) ∧ ((566329967/2500000000) ≤ Real.sin (117/512) ∧ Real.sin (117/512) ≤ (2265319869/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp83 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (37/64) 37 64 (1107987/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((10:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1148577/4194304) :=
  rpow_hi 10 (by norm_num) (9/16) 36 64 (1148577/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt85 : ((81761391/2500000000) ≤ Real.cos (1575/1024) ∧ Real.cos (1575/1024) ≤ (65409113/2000000000)) ∧ ((9994650629/10000000000) ≤ Real.sin (1575/1024) ∧ Real.sin (1575/1024) ≤ (999465063/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp86 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (37/64) 37 64 (1048587/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((11:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4354485/16777216) :=
  rpow_hi 11 (by norm_num) (9/16) 36 64 (4354485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((-4590164223/5000000000) ≤ Real.cos (5599/2048) ∧ Real.cos (5599/2048) ≤ (-1836065689/2000000000)) ∧ ((198252173/500000000) ≤ Real.sin (5599/2048) ∧ Real.sin (5599/2048) ≤ (3965043461/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (37/64) 37 64 (3988577/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((12:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4146491/16777216) :=
  rpow_hi 12 (by norm_num) (9/16) 36 64 (4146491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((-769721391/1000000000) ≤ Real.cos (1963/512) ∧ Real.cos (1963/512) ≤ (-7697213909/10000000000)) ∧ ((-1276759931/2000000000) ≤ Real.sin (1963/512) ∧ Real.sin (1963/512) ≤ (-3191899827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (37/64) 37 64 (952053/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((13:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (990985/4194304) :=
  rpow_hi 13 (by norm_num) (9/16) 36 64 (990985/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((-1987832923/2000000000) ≤ Real.cos (1665/512) ∧ Real.cos (1665/512) ≤ (-4969582307/5000000000)) ∧ ((-220273173/2000000000) ≤ Real.sin (1665/512) ∧ Real.sin (1665/512) ≤ (-137670733/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-828033053/1000000000) ≤ Real.cos (5215/2048) ∧ Real.cos (5215/2048) ≤ (-8280330529/10000000000)) ∧ ((700849109/1250000000) ≤ Real.sin (5215/2048) ∧ Real.sin (5215/2048) ≤ (5606792873/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((1951701083/2000000000) ≤ Real.cos (451/2048) ∧ Real.cos (451/2048) ≤ (1219813177/1250000000)) ∧ ((436878567/2000000000) ≤ Real.sin (451/2048) ∧ Real.sin (451/2048) ≤ (546098209/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-1236252563/1250000000) ≤ Real.cos (3369/1024) ∧ Real.cos (3369/1024) ≤ (-9890020503/10000000000)) ∧ ((-1479018069/10000000000) ≤ Real.sin (3369/1024) ∧ Real.sin (3369/1024) ≤ (-369754517/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((2211298263/2500000000) ≤ Real.cos (5937/1024) ∧ Real.cos (5937/1024) ≤ (8845193053/10000000000)) ∧ ((-4665035891/10000000000) ≤ Real.sin (5937/1024) ∧ Real.sin (5937/1024) ≤ (-466503589/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((-644129543/10000000000) ≤ Real.cos (3349/2048) ∧ Real.cos (3349/2048) ≤ (-322064771/5000000000)) ∧ ((9979233293/10000000000) ≤ Real.sin (3349/2048) ∧ Real.sin (3349/2048) ≤ (4989616647/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-4729278801/5000000000) ≤ Real.cos (7111/2048) ∧ Real.cos (7111/2048) ≤ (-9458557601/10000000000)) ∧ ((-3245872473/10000000000) ≤ Real.sin (7111/2048) ∧ Real.sin (7111/2048) ≤ (-405734059/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((231765031/625000000) ≤ Real.cos (10429/2048) ∧ Real.cos (10429/2048) ≤ (3708240497/10000000000)) ∧ ((-9287031411/10000000000) ≤ Real.sin (10429/2048) ∧ Real.sin (10429/2048) ≤ (-928703141/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((9667005779/10000000000) ≤ Real.cos (265/1024) ∧ Real.cos (265/1024) ≤ (483350289/500000000)) ∧ ((1279550629/5000000000) ≤ Real.sin (265/1024) ∧ Real.sin (265/1024) ≤ (2559101259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((4860539/5000000000) ≤ Real.cos (3215/2048) ∧ Real.cos (3215/2048) ≤ (9721079/10000000000)) ∧ ((399999811/400000000) ≤ Real.sin (3215/2048) ∧ Real.sin (3215/2048) ≤ (2499998819/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-186102177/200000000) ≤ Real.cos (2833/1024) ∧ Real.cos (2833/1024) ≤ (-9305108849/10000000000)) ∧ ((457830299/1250000000) ≤ Real.sin (2833/1024) ∧ Real.sin (2833/1024) ≤ (3662642393/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((-1869451807/2500000000) ≤ Real.cos (7921/2048) ∧ Real.cos (7921/2048) ≤ (-7477807227/10000000000)) ∧ ((-331972887/500000000) ≤ Real.sin (7921/2048) ∧ Real.sin (7921/2048) ≤ (-6639457739/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((347857929/2000000000) ≤ Real.cos (10009/2048) ∧ Real.cos (10009/2048) ≤ (869644823/5000000000)) ∧ ((-1969516403/2000000000) ≤ Real.sin (10009/2048) ∧ Real.sin (10009/2048) ≤ (-4923791007/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (37/64) 37 64 (912125/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((14:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3802097/16777216) :=
  rpow_hi 14 (by norm_num) (9/16) 36 64 (3802097/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (19/32) 38 64 (1389611/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((2:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (2809487/4194304) :=
  rpow_hi 2 (by norm_num) (37/64) 37 64 (2809487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (19/32) 38 64 (4369171/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((3:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4444821/8388608) :=
  rpow_hi 3 (by norm_num) (37/64) 37 64 (4444821/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (19/32) 38 64 (7366253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((4:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3763779/8388608) :=
  rpow_hi 4 (by norm_num) (37/64) 37 64 (3763779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (19/32) 38 64 (6452177/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((5:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (413531/1048576) :=
  rpow_hi 5 (by norm_num) (37/64) 37 64 (413531/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (19/32) 38 64 (5790185/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((6:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5954583/16777216) :=
  rpow_hi 6 (by norm_num) (37/64) 37 64 (5954583/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (19/32) 38 64 (1320939/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((7:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (170215/524288) :=
  rpow_hi 7 (by norm_num) (37/64) 37 64 (170215/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (19/32) 38 64 (4881013/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((8:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (5042213/16777216) :=
  rpow_hi 8 (by norm_num) (37/64) 37 64 (5042213/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (19/32) 38 64 (142229/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((9:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4710301/16777216) :=
  rpow_hi 9 (by norm_num) (37/64) 37 64 (4710301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (19/32) 38 64 (2137665/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((10:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4431953/16777216) :=
  rpow_hi 10 (by norm_num) (37/64) 37 64 (4431953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (19/32) 38 64 (2020053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((11:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (4194353/16777216) :=
  rpow_hi 11 (by norm_num) (37/64) 37 64 (4194353/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (19/32) 38 64 (1918341/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((12:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (1994291/8388608) :=
  rpow_hi 12 (by norm_num) (37/64) 37 64 (1994291/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (19/32) 38 64 (3658607/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((13:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3808217/16777216) :=
  rpow_hi 13 (by norm_num) (37/64) 37 64 (3808217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((-124113761/125000000) ≤ Real.cos (3339/1024) ∧ Real.cos (3339/1024) ≤ (-9929100879/10000000000)) ∧ ((-1188678141/10000000000) ≤ Real.sin (3339/1024) ∧ Real.sin (3339/1024) ≤ (-59433907/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt134 : ((-835889081/1000000000) ≤ Real.cos (1311/512) ∧ Real.cos (1311/512) ≤ (-8358890809/10000000000)) ∧ ((1372245979/2500000000) ≤ Real.sin (1311/512) ∧ Real.sin (1311/512) ≤ (5488983917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt135 : ((9716297251/10000000000) ≤ Real.cos (489/2048) ∧ Real.cos (489/2048) ≤ (2429074313/2500000000)) ∧ ((2365072457/10000000000) ≤ Real.sin (489/2048) ∧ Real.sin (489/2048) ≤ (1182536229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-394271573/400000000) ≤ Real.cos (6781/2048) ∧ Real.cos (6781/2048) ≤ (-2464197331/2500000000)) ∧ ((-84316431/500000000) ≤ Real.sin (6781/2048) ∧ Real.sin (6781/2048) ≤ (-1686328619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((2238566367/2500000000) ≤ Real.cos (11923/2048) ∧ Real.cos (11923/2048) ≤ (8954265469/10000000000)) ∧ ((-4452092757/10000000000) ≤ Real.sin (11923/2048) ∧ Real.sin (11923/2048) ≤ (-1113023189/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-22553417/250000000) ≤ Real.cos (1701/1024) ∧ Real.cos (1701/1024) ≤ (-902136679/10000000000)) ∧ ((9959224337/10000000000) ≤ Real.sin (1701/1024) ∧ Real.sin (1701/1024) ≤ (4979612169/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((-4683139283/5000000000) ≤ Real.cos (7167/2048) ∧ Real.cos (7167/2048) ≤ (-1873255713/2000000000)) ∧ ((-3503259317/10000000000) ≤ Real.sin (7167/2048) ∧ Real.sin (7167/2048) ≤ (-875814829/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((994672821/2500000000) ≤ Real.cos (10489/2048) ∧ Real.cos (10489/2048) ≤ (795738257/2000000000)) ∧ ((-9174421817/10000000000) ≤ Real.sin (10489/2048) ∧ Real.sin (10489/2048) ≤ (-1146802727/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((1917023069/2000000000) ≤ Real.cos (37/128) ∧ Real.cos (37/128) ≤ (4792557673/5000000000)) ∧ ((2850537459/10000000000) ≤ Real.sin (37/128) ∧ Real.sin (37/128) ≤ (142526873/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((-153806599/5000000000) ≤ Real.cos (205/128) ∧ Real.cos (205/128) ≤ (-307613197/10000000000)) ∧ ((4997633793/5000000000) ≤ Real.sin (205/128) ∧ Real.sin (205/128) ≤ (9995267587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((-588745703/625000000) ≤ Real.cos (5733/2048) ∧ Real.cos (5733/2048) ≤ (-9419931247/10000000000)) ∧ ((3356321691/10000000000) ≤ Real.sin (5733/2048) ∧ Real.sin (5733/2048) ≤ (839080423/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-906239151/1250000000) ≤ Real.cos (3995/1024) ∧ Real.cos (3995/1024) ≤ (-7249913207/10000000000)) ∧ ((-6887580017/10000000000) ≤ Real.sin (3995/1024) ∧ Real.sin (3995/1024) ≤ (-430473751/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((519892959/2500000000) ≤ Real.cos (315/64) ∧ Real.cos (315/64) ≤ (2079571837/10000000000)) ∧ ((-9781379299/10000000000) ≤ Real.sin (315/64) ∧ Real.sin (315/64) ≤ (-4890689649/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-9917645971/10000000000) ≤ Real.cos (6697/2048) ∧ Real.cos (6697/2048) ≤ (-991764597/1000000000)) ∧ ((-1280741347/10000000000) ≤ Real.sin (6697/2048) ∧ Real.sin (6697/2048) ≤ (-640370673/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((-527399761/625000000) ≤ Real.cos (2637/1024) ∧ Real.cos (2637/1024) ≤ (-337535847/400000000)) ∧ ((670744339/1250000000) ≤ Real.sin (2637/1024) ∧ Real.sin (2637/1024) ≤ (5365954713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((9671985583/10000000000) ≤ Real.cos (263/1024) ∧ Real.cos (263/1024) ≤ (604499099/625000000)) ∧ ((1270107759/5000000000) ≤ Real.sin (263/1024) ∧ Real.sin (263/1024) ≤ (2540215519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((-9818287643/10000000000) ≤ Real.cos (6825/2048) ∧ Real.cos (6825/2048) ≤ (-4909143821/5000000000)) ∧ ((-474422529/2500000000) ≤ Real.sin (6825/2048) ∧ Real.sin (6825/2048) ≤ (-379538023/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((905614259/1000000000) ≤ Real.cos (11971/2048) ∧ Real.cos (11971/2048) ≤ (9056142591/10000000000)) ∧ ((-2120511813/5000000000) ≤ Real.sin (11971/2048) ∧ Real.sin (11971/2048) ≤ (-33928189/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((-57734483/500000000) ≤ Real.cos (1727/1024) ∧ Real.cos (1727/1024) ≤ (-1154689659/10000000000)) ∧ ((9933110881/10000000000) ≤ Real.sin (1727/1024) ∧ Real.sin (1727/1024) ≤ (4966555441/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-4632580451/5000000000) ≤ Real.cos (903/256) ∧ Real.cos (903/256) ≤ (-9265160901/10000000000)) ∧ ((-1881275729/5000000000) ≤ Real.sin (903/256) ∧ Real.sin (903/256) ≤ (-3762551457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((1060326501/2500000000) ≤ Real.cos (2637/512) ∧ Real.cos (2637/512) ≤ (848261201/2000000000)) ∧ ((-4528005173/5000000000) ≤ Real.sin (2637/512) ∧ Real.sin (2637/512) ≤ (-1811202069/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((4747220503/5000000000) ≤ Real.cos (327/1024) ∧ Real.cos (327/1024) ≤ (9494441007/10000000000)) ∧ ((784840349/2500000000) ≤ Real.sin (327/1024) ∧ Real.sin (327/1024) ≤ (3139361397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((-123952857/2000000000) ≤ Real.cos (209/128) ∧ Real.cos (209/128) ≤ (-154941071/2500000000)) ∧ ((9980776133/10000000000) ≤ Real.sin (209/128) ∧ Real.sin (209/128) ≤ (4990388067/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt156 : ((-238116819/250000000) ≤ Real.cos (725/256) ∧ Real.cos (725/256) ≤ (-9524672759/10000000000)) ∧ ((304640917/1000000000) ≤ Real.sin (725/256) ∧ Real.sin (725/256) ≤ (3046409171/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt157 : ((-7010309263/10000000000) ≤ Real.cos (2015/512) ∧ Real.cos (2015/512) ≤ (-3505154631/5000000000)) ∧ ((-7131308719/10000000000) ≤ Real.sin (2015/512) ∧ Real.sin (2015/512) ≤ (-3565654359/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt158 : ((302761577/1250000000) ≤ Real.cos (1269/256) ∧ Real.cos (1269/256) ≤ (2422092617/10000000000)) ∧ ((-9702240327/10000000000) ≤ Real.sin (1269/256) ∧ Real.sin (1269/256) ≤ (-4851120163/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt159 : ((9303352011/10000000000) ≤ Real.cos (12099/2048) ∧ Real.cos (12099/2048) ≤ (2325838003/2500000000)) ∧ ((-458387823/1250000000) ≤ Real.sin (12099/2048) ∧ Real.sin (12099/2048) ≤ (-3667102583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-((37/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (37/64) 37 64 (1752919/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((15:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (1828685/8388608) :=
  rpow_hi 15 (by norm_num) (9/16) 36 64 (1828685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-((19/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (19/32) 38 64 (437639/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((14:ℕ)):ℝ)^(-((37/64):ℝ)) ≤ (3648505/16777216) :=
  rpow_hi 14 (by norm_num) (37/64) 37 64 (3648505/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (14039/1024) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14039/1024) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4865546633933998773/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (4865546633933998773/512000000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3376241/1048576) (3395471/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6613/2048) (9615/1048576) (by norm_num) hx2
  have hc2r : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953396841/10000000000) := cos_encl2 _ (6613/2048) (isub (-398793029/400000000) (-9953396841/10000000000) (imul_py (-2490455171/2500000000) (-4980700941/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-8005041/10000000000) (8005041/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-781617409/10000000000) := sin_encl2 _ (6613/2048) (iadd (-241086377/2500000000) (-781617409/10000000000) (imul_py (-87299981/1000000000) (-872963107/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-45672849/5000000000) (45672849/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953396841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-781617409/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-825773819/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-815532123/1250000000) := imul_px (-825773819/1250000000) (-815532123/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-319496567/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-256167463/5000000000) := imul_px (-319496567/5000000000) (-256167463/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (424226181/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (434467877/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-319496567/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-256167463/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7711708960299255971/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (7711708960299255971/512000000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2616783/1048576) (2647601/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5141/2048) (15409/1048576) (by norm_num) hx3
  have hc3r : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399238719/500000000) := cos_encl2 _ (5141/2048) (isub (-8159115381/10000000000) (-399238719/500000000) (imul_py (-1614476137/2000000000) (-2017877269/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-10841837/1250000000) (10841837/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6020884731/10000000000) := sin_encl2 _ (5141/2048) (iadd (1156599493/2000000000) (6020884731/10000000000) (imul_nn (1475405613/2500000000) (184445617/312500000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-118624987/10000000000) (118624987/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-399238719/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6020884731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1062410793/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2044027617/5000000000) := imul_px (-1062410793/2500000000) (-2044027617/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (185049163/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (97998567/312500000) := imul_nn (185049163/625000000) (97998567/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-213958431/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-306156109/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1160896737/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1311809609/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9731093267874525681/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (9731093267874525681/512000000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (41021/262144) (50627/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (179/1024) (4803/262144) (by norm_num) hx4
  have hc4r : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (617466881/625000000) := cos_encl2 _ (179/1024) (isub (9814087519/10000000000) (617466881/625000000) (imul_nn (4922976179/5000000000) (9847605257/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-31864839/10000000000) (31864839/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (239948223/1250000000) := sin_encl2 _ (179/1024) (iadd (1558438399/10000000000) (239948223/1250000000) (imul_nn (869433067/5000000000) (1739158049/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-36085547/2000000000) (36085547/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (617466881/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (239948223/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2108334207/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (433771167/1000000000) := imul_nn (2108334207/5000000000) (433771167/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (669590317/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (842819461/10000000000) := imul_nn (669590317/10000000000) (842819461/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (336083469/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (931349863/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2991383791/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3466438679/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22594898852649231513/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (22594898852649231513/1024000000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3371609/1048576) (3416487/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6629/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1241508811/1250000000) := cos_encl2 _ (6629/2048) (isub (-9975043057/10000000000) (-1241508811/1250000000) (imul_py (-9954696433/10000000000) (-1244052139/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-79479/39062500) (79479/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-46097243/625000000) := sin_encl2 _ (6629/2048) (iadd (-1163824607/10000000000) (-46097243/625000000) (imul_py (-9507991/100000000) (-190116279/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-213025507/10000000000) (213025507/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1241508811/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-46097243/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-191810111/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3724815327/10000000000) := imul_px (-191810111/500000000) (-3724815327/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-447583687/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-276604911/10000000000) := imul_px (-447583687/10000000000) (-276604911/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-47536753/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (4673/80000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (317975013/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (398729221/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25154511188479551719/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (25154511188479551719/1024000000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5993025/1048576) (6043071/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5877/1024) (25023/1048576) (by norm_num) hx6
  have hc6r : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1085040417/1250000000) := cos_encl2 _ (5877/1024) (isub (8430896291/10000000000) (1085040417/1250000000) (imul_nn (1069298947/1250000000) (8556828051/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-24699057/2000000000) (24699057/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4969334737/10000000000) := sin_encl2 _ (5877/1024) (iadd (-5379205009/10000000000) (-4969334737/10000000000) (imul_py (-64687583/125000000) (-2586766553/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-204198369/10000000000) (204198369/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1085040417/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4969334737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1414678093/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (748943111/2500000000) := imul_nn (1414678093/5000000000) (748943111/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-371296633/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1667677729/10000000000) := imul_px (-371296633/2000000000) (-1667677729/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (147124291/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2996356569/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (687316939/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1522156039/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27318632582574426781/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (27318632582574426781/1024000000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1620687/1048576) (1674545/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1609/1024) (26929/1048576) (by norm_num) hx7
  have hc7r : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (50377839/2000000000) := cos_encl2 _ (1609/1024) (isub (-261742283/10000000000) (50377839/2000000000) (imul_py (-4927357/10000000000) (-4925731/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-128407463/5000000000) (128407463/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000125329/10000000000) := sin_encl2 _ (1609/1024) (iadd (2499143637/2500000000) (10000125329/10000000000) (imul_nn (999670109/1000000000) (9999998787/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-63271/5000000000) (63271/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (50377839/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10000125329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-82432251/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (619759/78125000) := imul_px (-82432251/10000000000) (619759/78125000) hp7 hc7 (by norm_num)
  have hi7 : (5964849/19531250) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1574703223/5000000000) := imul_nn (5964849/19531250) (1574703223/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (454311281/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3075685721/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3741319627/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (934312497/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29193279803630091139/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (29193279803630091139/1024000000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1770163/524288) (1798989/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6971/2048) (14413/524288) (by norm_num) hx8
  have hc8r : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1916653649/2000000000) := cos_encl2 _ (6971/2048) (isub (-304045027/312500000) (-1916653649/2000000000) (imul_py (-9658179309/10000000000) (-48272649/50000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-14252311/2000000000) (14252311/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1162862501/5000000000) := sin_encl2 _ (6971/2048) (iadd (-357215389/1250000000) (-1162862501/5000000000) (imul_py (-1296106907/5000000000) (-25912343/100000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-132754649/5000000000) (132754649/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1916653649/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1162862501/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-707649827/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-21085457/78125000) := imul_px (-707649827/2500000000) (-21085457/78125000) hp8 hc8 (by norm_num)
  have hi8 : (-415700613/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-327497289/5000000000) := imul_px (-415700613/5000000000) (-327497289/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-559042903/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (15069889/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2909918401/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4016567907/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7711708960302513019/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15453080452411901663/512000000000000000) := imul_nn (7711708960302513019/256000000000000000) (15453080452411901663/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5233419/1048576) (5294325/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10281/2048) (30453/1048576) (by norm_num) hx9
  have hc9r : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3304800949/10000000000) := cos_encl2 _ (10281/2048) (isub (42967931/156250000) (3304800949/10000000000) (imul_nn (302673577/1000000000) (3028012763/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-138394093/5000000000) (138394093/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1887715521/2000000000) := sin_encl2 _ (10281/2048) (iadd (-4809238727/5000000000) (-1887715521/2000000000) (imul_py (-595658573/625000000) (-9526517891/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-43970143/5000000000) (43970143/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3304800949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1887715521/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (180207431/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (896528341/10000000000) := imul_nn (180207431/2500000000) (896528341/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-81540819/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2474086173/10000000000) := imul_px (-81540819/312500000) (-2474086173/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (161786821/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (636637783/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (300612193/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (771240867/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3232599212053027129/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8097040479516699477/256000000000000000) := imul_nn (3232599212053027129/102400000000000000) (8097040479516699477/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159477/1048576) (223499/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (187/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9889157851/10000000000) := cos_encl2 _ (187/1024) (isub (1954739043/2000000000) (9889157851/10000000000) (imul_nn (9829135367/10000000000) (9833717699/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6930019/1250000000) (6930019/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (264530377/1250000000) := sin_encl2 _ (187/1024) (iadd (757493979/5000000000) (264530377/1250000000) (imul_nn (907596183/5000000000) (113502413/625000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-37525551/1250000000) (37525551/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9889157851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (264530377/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2402611563/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (504010471/2000000000) := imul_nn (2402611563/10000000000) (504010471/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (18621041/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (134820459/2500000000) := imul_nn (18621041/500000000) (134820459/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (160274899/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3793327921/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (673033013/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (208176357/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16832025867401587963/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16864397453597216679/512000000000000000) := imul_nn (16832025867401587963/512000000000000000) (16864397453597216679/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1529965/1048576) (1596307/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3053/2048) (33171/1048576) (by norm_num) hx11
  have hc11r : (484151367/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115210973/10000000000) := cos_encl2 _ (3053/2048) (isub (484151367/10000000000) (1115210973/10000000000) (imul_nn (799481053/10000000000) (799881287/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-157664843/5000000000) (157664843/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (993766683/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9993261873/10000000000) := sin_encl2 _ (3053/2048) (iadd (993766683/1000000000) (9993261873/10000000000) (imul_nn (498148527/500000000) (9967958163/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-2530371/1000000000) (2530371/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (484151367/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1115210973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (993766683/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9993261873/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (112300633/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (53710653/2000000000) := imul_nn (112300633/10000000000) (53710653/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (576269303/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1203235603/5000000000) := imul_nn (576269303/2500000000) (1203235603/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2676699017/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2030940593/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (119124409/400000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (561029347/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (34885604456360577457/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17476348467965284469/512000000000000000) := imul_nn (34885604456360577457/1024000000000000000) (17476348467965284469/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1390185/524288) (1424791/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (2749/1024) (17303/524288) (by norm_num) hx12
  have hc12r : (-4559669413/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8823183131/10000000000) := cos_encl2 _ (2749/1024) (isub (-4559669413/5000000000) (-8823183131/10000000000) (imul_py (-8973704493/10000000000) (-1121102183/1250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-145634333/10000000000) (145634333/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4114219011/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (941787579/2000000000) := sin_encl2 _ (2749/1024) (iadd (4114219011/10000000000) (941787579/2000000000) (imul_nn (882075373/2000000000) (4412780041/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-148078927/5000000000) (148078927/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4559669413/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8823183131/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4114219011/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (941787579/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-260681277/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1940881239/10000000000) := imul_px (-260681277/1250000000) (-1940881239/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (22625651/250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (269215119/2500000000) := imul_nn (22625651/250000000) (269215119/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (591248801/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2120999947/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (776627253/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1391273813/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36009324029389349361/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1803928883103327019/51200000000000000) := imul_nn (36009324029389349361/1024000000000000000) (1803928883103327019/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (982867/262144) (1000621/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (1937/512) (8877/262144) (by norm_num) hx13
  have hc13r : (-8213995381/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1951017583/2500000000) := cos_encl2 _ (1937/512) (isub (-8213995381/10000000000) (-1951017583/2500000000) (imul_py (-100141619/125000000) (-8006736193/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-202665861/10000000000) (202665861/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6256152381/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1427536137/2500000000) := sin_encl2 _ (1937/512) (iadd (-6256152381/10000000000) (-1427536137/2500000000) (imul_py (-5984864187/10000000000) (-2990716371/5000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-135644097/5000000000) (135644097/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-8213995381/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1951017583/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6256152381/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1427536137/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-89561409/500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-817488519/5000000000) := imul_px (-89561409/500000000) (-817488519/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1364280831/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-239258613/2000000000) := imul_px (-1364280831/10000000000) (-239258613/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1199979379/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (486022909/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1259427717/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4368802187/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-197446807/10000000000) (487491623/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (34533409607/10000000000) (30005650177/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-1164298317/500000000) (-10627350747/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (552499823/500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (39244090483/10000000000) := iadd (552499823/500000000) (39244090483/10000000000) (iadd (85839907/25000000) (60498791977/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8241655247/5000000000) (1335234031/2000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-1774825889/10000000000) (-983927903/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-17735650803/10000000000) (-3110361969/2000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (26213627/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (26186646847/10000000000) := isub (26213627/5000000000) (26186646847/10000000000) (isub (-15499382591/10000000000) (2112749011/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (127732581/2000000000) (727686449/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-374804183/200000000) (-1640113119/1000000000) hT hi13 (by norm_num)
  have hY := iadd (-3620309249/2000000000) (-15673444741/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6151224507/2500000000) (-5603867831/2500000000) hT hr13 (by norm_num)
  have v2 := imul_nx (233650989/5000000000) (34639943/625000000) hM hi13 (by norm_num)
  have hYI := isub (-6289784279/2500000000) (-11441386651/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-377868537903/2000000000) (-940974812507/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (25706176757/10000000000) (15024108887/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (307694442357/10000000000) (169212193357/5000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-256213797/625000000) (-1537606049/5000000000) hwi hi13 (by norm_num)
  have hZ := iadd (60719004321/2000000000) (41918646827/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1345580361/2500000000) (-4202900873/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (56284082127/2500000000) (5155188029/200000000) hw hi13 (by norm_num)
  have hZI := isub (-131570861447/5000000000) (-229339229381/10000000000) g3 g4 (by norm_num)
  have hPR2 : (20832840763/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (50444537803/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9807007989/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (1864804607/500000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20832840763/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9807007989/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (19/32) (39/64) (7033/512) (914653/4194304) (20832840763/10000000000) (9807007989/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (14039/1024) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14039/1024) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp36 rp37 h1 h2
  have hx2r : (4865546633933998773/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (4865546633933998773/512000000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3376241/1048576) (3395471/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6613/2048) (9615/1048576) (by norm_num) hx2
  have hc2r : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953396841/10000000000) := cos_encl2 _ (6613/2048) (isub (-398793029/400000000) (-9953396841/10000000000) (imul_py (-2490455171/2500000000) (-4980700941/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-8005041/10000000000) (8005041/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-781617409/10000000000) := sin_encl2 _ (6613/2048) (iadd (-241086377/2500000000) (-781617409/10000000000) (imul_py (-87299981/1000000000) (-872963107/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-45672849/5000000000) (45672849/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953396841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-781617409/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6535028769/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6453977783/10000000000) := imul_px (-6535028769/10000000000) (-6453977783/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-63210991/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-253408031/5000000000) := imul_px (-63210991/1000000000) (-253408031/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3464971231/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3546022217/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-63210991/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-253408031/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp38 rp39 h1 h2
  have hx3r : (7711708960299255971/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (7711708960299255971/512000000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2616783/1048576) (2647601/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5141/2048) (15409/1048576) (by norm_num) hx3
  have hc3r : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399238719/500000000) := cos_encl2 _ (5141/2048) (isub (-8159115381/10000000000) (-399238719/500000000) (imul_py (-1614476137/2000000000) (-2017877269/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-10841837/1250000000) (10841837/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6020884731/10000000000) := sin_encl2 _ (5141/2048) (iadd (1156599493/2000000000) (6020884731/10000000000) (imul_nn (1475405613/2500000000) (184445617/312500000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-118624987/10000000000) (118624987/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-399238719/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6020884731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4177317001/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-100461977/250000000) := imul_px (-4177317001/10000000000) (-100461977/250000000) hp3 hc3 (by norm_num)
  have hi3 : (363799483/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1541291119/5000000000) := imul_nn (363799483/1250000000) (1541291119/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-71234577/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-472456863/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1139142977/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (80492693/312500000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp40 rp41 h1 h2
  have hx4r : (9731093267874525681/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (9731093267874525681/512000000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (41021/262144) (50627/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (179/1024) (4803/262144) (by norm_num) hx4
  have hc4r : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (617466881/625000000) := cos_encl2 _ (179/1024) (isub (9814087519/10000000000) (617466881/625000000) (imul_nn (4922976179/5000000000) (9847605257/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-31864839/10000000000) (31864839/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (239948223/1250000000) := sin_encl2 _ (179/1024) (iadd (1558438399/10000000000) (239948223/1250000000) (imul_nn (869433067/5000000000) (1739158049/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-36085547/2000000000) (36085547/2000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (617466881/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (239948223/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (825262821/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4244763289/10000000000) := imul_nn (825262821/2000000000) (4244763289/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (81905301/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (412379773/5000000000) := imul_nn (81905301/1250000000) (412379773/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (682793667/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1886153213/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1466764181/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1700262861/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp42 rp43 h1 h2
  have hx5r : (22594898852649231513/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (22594898852649231513/1024000000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3371609/1048576) (3416487/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6629/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1241508811/1250000000) := cos_encl2 _ (6629/2048) (isub (-9975043057/10000000000) (-1241508811/1250000000) (imul_py (-9954696433/10000000000) (-1244052139/1250000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-79479/39062500) (79479/39062500) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-46097243/625000000) := sin_encl2 _ (6629/2048) (iadd (-1163824607/10000000000) (-46097243/625000000) (imul_py (-9507991/100000000) (-190116279/2000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-213025507/10000000000) (213025507/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1241508811/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-46097243/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-467616783/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3632313937/10000000000) := imul_px (-467616783/1250000000) (-3632313937/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-436468427/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-134867877/5000000000) := imul_px (-436468427/10000000000) (-134867877/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-326965929/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (139992489/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (499411987/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (195674373/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp44 rp45 h1 h2
  have hx6r : (25154511188479551719/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (25154511188479551719/1024000000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5993025/1048576) (6043071/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5877/1024) (25023/1048576) (by norm_num) hx6
  have hc6r : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1085040417/1250000000) := cos_encl2 _ (5877/1024) (isub (8430896291/10000000000) (1085040417/1250000000) (imul_nn (1069298947/1250000000) (8556828051/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-24699057/2000000000) (24699057/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4969334737/10000000000) := sin_encl2 _ (5877/1024) (iadd (-5379205009/10000000000) (-4969334737/10000000000) (imul_py (-64687583/125000000) (-2586766553/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-204198369/10000000000) (204198369/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1085040417/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4969334737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1375621691/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1456532467/5000000000) := imul_nn (1375621691/5000000000) (1456532467/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-902614619/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-810818259/5000000000) := imul_px (-902614619/5000000000) (-810818259/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2424277453/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3053057423/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (691830697/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (30183069/200000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (27318632582574426781/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (27318632582574426781/1024000000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1620687/1048576) (1674545/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1609/1024) (26929/1048576) (by norm_num) hx7
  have hc7r : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (50377839/2000000000) := cos_encl2 _ (1609/1024) (isub (-261742283/10000000000) (50377839/2000000000) (imul_py (-4927357/10000000000) (-4925731/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-128407463/5000000000) (128407463/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000125329/10000000000) := sin_encl2 _ (1609/1024) (iadd (2499143637/2500000000) (10000125329/10000000000) (imul_nn (999670109/1000000000) (9999998787/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-63271/5000000000) (63271/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (50377839/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10000125329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-79963633/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (76953463/10000000000) := imul_px (-79963633/10000000000) (76953463/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1481271641/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (61101809/200000000) := imul_nn (1481271641/5000000000) (61101809/200000000) hp7 hs7 (by norm_num)
  have hS7 : (117215691/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1565005443/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3654373979/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (45642439/100000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp48 rp49 h1 h2
  have hx8r : (29193279803630091139/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (29193279803630091139/1024000000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1770163/524288) (1798989/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6971/2048) (14413/524288) (by norm_num) hx8
  have hc8r : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1916653649/2000000000) := cos_encl2 _ (6971/2048) (isub (-304045027/312500000) (-1916653649/2000000000) (imul_py (-9658179309/10000000000) (-48272649/50000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-14252311/2000000000) (14252311/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1162862501/5000000000) := sin_encl2 _ (6971/2048) (iadd (-357215389/1250000000) (-1162862501/5000000000) (imul_py (-1296106907/5000000000) (-25912343/100000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-132754649/5000000000) (132754649/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1916653649/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1162862501/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-10703547/39062500) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2612655349/10000000000) := imul_px (-10703547/39062500) (-2612655349/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-402411103/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-317027433/5000000000) := imul_px (-402411103/5000000000) (-317027433/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-98948553/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (517355537/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2849551773/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1965094517/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp50 rp51 h1 h2
  have hx9r : (7711708960302513019/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15453080452411901663/512000000000000000) := imul_nn (7711708960302513019/256000000000000000) (15453080452411901663/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5233419/1048576) (5294325/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10281/2048) (30453/1048576) (by norm_num) hx9
  have hc9r : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3304800949/10000000000) := cos_encl2 _ (10281/2048) (isub (42967931/156250000) (3304800949/10000000000) (imul_nn (302673577/1000000000) (3028012763/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-138394093/5000000000) (138394093/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1887715521/2000000000) := sin_encl2 _ (10281/2048) (iadd (-4809238727/5000000000) (-1887715521/2000000000) (imul_py (-595658573/625000000) (-9526517891/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-43970143/5000000000) (43970143/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3304800949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1887715521/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (348251209/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (866271591/10000000000) := imul_nn (348251209/5000000000) (866271591/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-252124527/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2390588157/10000000000) := imul_px (-252124527/1000000000) (-2390588157/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (150354103/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (172953391/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (328306503/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1539600877/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp52 rp53 h1 h2
  have hx10r : (3232599212053027129/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8097040479516699477/256000000000000000) := imul_nn (3232599212053027129/102400000000000000) (8097040479516699477/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159477/1048576) (223499/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (187/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9889157851/10000000000) := cos_encl2 _ (187/1024) (isub (1954739043/2000000000) (9889157851/10000000000) (imul_nn (9829135367/10000000000) (9833717699/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-6930019/1250000000) (6930019/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (264530377/1250000000) := sin_encl2 _ (187/1024) (iadd (757493979/5000000000) (264530377/1250000000) (imul_nn (907596183/5000000000) (113502413/625000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-37525551/1250000000) (37525551/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9889157851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (264530377/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2317706701/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2430998031/10000000000) := imul_nn (2317706701/10000000000) (2430998031/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (17963/500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (520224541/10000000000) := imul_nn (17963/500000) (520224541/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2618414907/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3814625159/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (687566503/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1029912709/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp54 rp55 h1 h2
  have hx11r : (16832025867401587963/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16864397453597216679/512000000000000000) := imul_nn (16832025867401587963/512000000000000000) (16864397453597216679/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1529965/1048576) (1596307/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3053/2048) (33171/1048576) (by norm_num) hx11
  have hc11r : (484151367/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115210973/10000000000) := cos_encl2 _ (3053/2048) (isub (484151367/10000000000) (1115210973/10000000000) (imul_nn (799481053/10000000000) (799881287/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-157664843/5000000000) (157664843/5000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (993766683/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9993261873/10000000000) := sin_encl2 _ (3053/2048) (iadd (993766683/1000000000) (9993261873/10000000000) (imul_nn (498148527/500000000) (9967958163/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-2530371/1000000000) (2530371/1000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (484151367/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1115210973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (993766683/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9993261873/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (108170899/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (25867749/1000000000) := imul_nn (108170899/10000000000) (25867749/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (444062097/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2317975659/10000000000) := imul_nn (444062097/2000000000) (2317975659/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1363292903/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4073302649/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (726969247/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4377801077/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp56 rp57 h1 h2
  have hx12r : (34885604456360577457/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17476348467965284469/512000000000000000) := imul_nn (34885604456360577457/1024000000000000000) (17476348467965284469/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1390185/524288) (1424791/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (2749/1024) (17303/524288) (by norm_num) hx12
  have hc12r : (-4559669413/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8823183131/10000000000) := cos_encl2 _ (2749/1024) (isub (-4559669413/5000000000) (-8823183131/10000000000) (imul_py (-8973704493/10000000000) (-1121102183/1250000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-145634333/10000000000) (145634333/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4114219011/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (941787579/2000000000) := sin_encl2 _ (2749/1024) (iadd (4114219011/10000000000) (941787579/2000000000) (imul_nn (882075373/2000000000) (4412780041/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-148078927/5000000000) (148078927/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4559669413/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8823183131/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4114219011/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (941787579/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1003015429/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1866967193/10000000000) := imul_px (-1003015429/5000000000) (-1866967193/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (435280091/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (517925417/5000000000) := imul_nn (435280091/5000000000) (517925417/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (180138737/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (68947983/312500000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (377843717/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5413651911/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-215462447/2500000000) (-54041621/2000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (10360445201/2000000000) (14872739801/2000000000) hT hI12 (by norm_num)
  have e3 := icmul (-3009046287/1250000000) (-5600901579/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (26868005921/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (6461235573/1250000000) := iadd (26868005921/10000000000) (6461235573/1250000000) (iadd (50940376217/10000000000) (740934909/100000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (987878019/1000000000) (15153473889/5000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-1057353889/5000000000) (-708456969/5000000000) hM hI12 (by norm_num)
  have f3 := icmul (1305840273/1250000000) (1553776251/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-28362897/250000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (5493733343/2500000000) := isub (-28362897/250000000) (5493733343/2500000000) (isub (705980883/625000000) (8105413889/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (700112697/10000000000) (195901451/2500000000) hM hr12 (by norm_num)
  have u2 := imul_nn (1491918261/1250000000) (2845757389/2000000000) hT hi12 (by norm_num)
  have hY := iadd (2527091757/2000000000) (15012392749/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5511099619/2000000000) (-25596047287/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-404629233/10000000000) (-81615017/2500000000) hM hi12 (by norm_num)
  have hYI := isub (-27229038027/10000000000) (-12595709027/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1889308509827/10000000000) (-1881915445327/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (599810791/200000000) (34340820313/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (175673719821/5000000000) (3790011171/100000000) hw hr12 (by norm_num)
  have g2 := imul_nn (652714239/2500000000) (3557196737/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (176979148299/5000000000) (382558313837/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1722218631/2500000000) (-349945959/625000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-195704179559/10000000000) (-163832065259/10000000000) hw hi12 (by norm_num)
  have hZI := isub (31388638147/2000000000) (38021008843/2000000000) g3 g4 (by norm_num)
  have hPR2 : (2727481659/1250000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (960576203/200000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2510215283/2000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (7381925261/2000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2727481659/1250000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2510215283/2000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (39/64) (5/8) (7033/512) (230661/1048576) (2727481659/1250000000) (2510215283/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (28159/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (28159/2048) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp59 rp60 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9759165728706262303/1024000000000000000) := imul_nn (2437452060435772731/256000000000000000) (9759165728706262303/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1697697/524288) (1702495/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6641/2048) (2399/524288) (by norm_num) hx2
  have hc2r : (-1244196489/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4972116461/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244196489/1250000000) (-4972116461/5000000000) (imul_py (-4974477247/5000000000) (-497442517/500000000) pt58.1 hd2.1 (by norm_num)) (imul_nx (-2308709/5000000000) (2308709/5000000000) pt58.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1054634469/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-192715291/2000000000) := sin_encl2 _ (6641/2048) (iadd (-1054634469/10000000000) (-192715291/2000000000) (imul_py (-201822149/2000000000) (-1009100179/10000000000) pt58.2 hd2.1 (by norm_num)) (imul_nx (-11380931/2500000000) (11380931/2500000000) pt58.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1244196489/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4972116461/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1054634469/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-192715291/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-842480153/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3330490671/5000000000) := imul_px (-842480153/1250000000) (-3330490671/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-714122421/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-322717943/5000000000) := imul_px (-714122421/10000000000) (-322717943/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (407519847/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1669509329/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-714122421/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-322717943/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp62 rp63 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30935823436630342841/2048000000000000000) := imul_nn (3863270113098131437/256000000000000000) (30935823436630342841/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323545/524288) (1331175/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5185/2048) (3815/524288) (by norm_num) hx3
  have hc3r : (-4119495281/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8155421113/10000000000) := cos_encl2 _ (5185/2048) (isub (-4119495281/5000000000) (-8155421113/10000000000) (imul_py (-4098657173/5000000000) (-8197097329/10000000000) pt61.1 hd3.1 (by norm_num)) (imul_px (-5209527/1250000000) (5209527/1250000000) pt61.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (566768123/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5787128953/10000000000) := sin_encl2 _ (5185/2048) (iadd (566768123/1000000000) (5787128953/10000000000) (imul_nn (1431832319/2500000000) (5727480907/10000000000) pt61.2 hd3.1 (by norm_num)) (imul_nx (-29824023/5000000000) (29824023/5000000000) pt61.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4119495281/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8155421113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (566768123/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5787128953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4441129507/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4321261243/10000000000) := imul_px (-4441129507/10000000000) (-4321261243/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (600619659/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (389935347/1250000000) := imul_nn (600619659/2000000000) (389935347/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-1180970731/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-196448517/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1144487937/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (247404689/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp65 rp66 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1951833145740002201/102400000000000000) := imul_nn (4874904120874815807/256000000000000000) (1951833145740002201/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (12647/65536) (13849/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (207/1024) (601/65536) (by norm_num) hx4
  have hc4r : (1955510171/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907393483/5000000000) := cos_encl2 _ (207/1024) (isub (1955510171/2000000000) (4907393483/5000000000) (imul_nn (153061921/156250000) (9796374877/10000000000) pt64.1 hd4.1 (by norm_num)) (imul_px (-18412089/10000000000) (18412089/10000000000) pt64.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917822427/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2097582797/10000000000) := sin_encl2 _ (207/1024) (iadd (1917822427/10000000000) (2097582797/10000000000) (imul_nn (2007660399/10000000000) (80309793/400000000) pt64.2 hd4.1 (by norm_num)) (imul_px (-22459493/2500000000) (22459493/2500000000) pt64.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1955510171/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4907393483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917822427/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2097582797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4386963383/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1125025289/2500000000) := imul_nn (4386963383/10000000000) (1125025289/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (107560381/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (30054571/312500000) := imul_nn (107560381/1250000000) (30054571/312500000) hp4 hs4 (by norm_num)
  have hS4 : (801498163/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3517858571/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1574729461/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1717896581/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp68 rp69 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4532016217625688341/204800000000000000) := imul_nn (11319176838142463511/512000000000000000) (4532016217625688341/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (106765/32768) (107475/32768) hx5r (by norm_num)
  have hd5 := dtrig _ (6695/2048) (355/32768) (by norm_num) hx5
  have hc5r : (-2483165563/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9904539589/10000000000) := cos_encl2 _ (6695/2048) (isub (-2483165563/2500000000) (-9904539589/10000000000) (imul_py (-4959445983/5000000000) (-79346479/80000000) pt67.1 hd5.1 (by norm_num)) (imul_nx (-6885143/5000000000) (6885143/5000000000) pt67.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-344628559/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-232704449/2000000000) := sin_encl2 _ (6695/2048) (iadd (-344628559/2500000000) (-232704449/2000000000) (imul_py (-1271055537/10000000000) (-79436309/625000000) pt67.2 hd5.1 (by norm_num)) (imul_nx (-107458699/10000000000) (107458699/10000000000) pt67.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2483165563/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9904539589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-344628559/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-232704449/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-100423461/250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3906088891/10000000000) := imul_px (-100423461/250000000) (-3906088891/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-557494727/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-458862451/10000000000) := imul_px (-557494727/10000000000) (-458862451/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-202736447/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-4852879/125000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (518392839/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2976930711/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp71 rp72 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10090830978803572451/409600000000000000) := imul_nn (12601444347074341993/512000000000000000) (10090830978803572451/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1510621/262144) (1516835/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5913/1024) (3107/262144) (by norm_num) hx6
  have hc6r : (4337545329/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8791169903/10000000000) := cos_encl2 _ (5913/1024) (isub (4337545329/5000000000) (8791169903/10000000000) (imul_nn (873282357/1000000000) (8733436991/10000000000) pt70.1 hd6.1 (by norm_num)) (imul_nx (-3608307/625000000) (3608307/625000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4974555897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4767191753/10000000000) := sin_encl2 _ (5913/1024) (iadd (-4974555897/10000000000) (-4767191753/10000000000) (imul_py (-1217761223/2500000000) (-2435351379/5000000000) pt70.2 hd6.1 (by norm_num)) (imul_px (-20702201/2000000000) (20702201/2000000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4337545329/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8791169903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4974555897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4767191753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (307896757/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3208756663/10000000000) := imul_nn (307896757/1000000000) (3208756663/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1815701387/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1691974111/10000000000) := imul_px (-1815701387/10000000000) (-1691974111/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1134010891/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2820526343/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (97032851/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (6424783/50000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp74 rp75 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13698720971818412109/512000000000000000) := imul_nn (13685586078299447507/512000000000000000) (13698720971818412109/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (209311/131072) (212705/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3297/2048) (1697/131072) (by norm_num) hx7
  have hc7r : (-103988443/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65291351/2500000000) := cos_encl2 _ (3297/2048) (isub (-103988443/2000000000) (-65291351/2500000000) (imul_py (-195285089/5000000000) (-390537441/10000000000) pt73.1 hd7.1 (by norm_num)) (imul_px (-129372037/10000000000) (129372037/10000000000) pt73.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4993237797/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9997426581/10000000000) := sin_encl2 _ (3297/2048) (iadd (4993237797/5000000000) (9997426581/10000000000) (imul_nn (9991532339/10000000000) (2498092459/2500000000) pt73.2 hd7.1 (by norm_num)) (imul_nx (-1011349/2000000000) (1011349/2000000000) pt73.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-103988443/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-65291351/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4993237797/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9997426581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-43503847/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-84789711/10000000000) := imul_px (-43503847/2500000000) (-84789711/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1621099837/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3345960389/10000000000) := imul_nn (1621099837/5000000000) (3345960389/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1047003197/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (341967079/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2009231241/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4630916989/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp77 rp78 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58554994372187591593/2048000000000000000) := imul_nn (14624712362627710733/512000000000000000) (58554994372187591593/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1798873/524288) (1813287/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7055/2048) (7207/524288) (by norm_num) hx8
  have hc8r : (-2396203061/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1900363251/2000000000) := cos_encl2 _ (7055/2048) (isub (-2396203061/2500000000) (-1900363251/2000000000) (imul_py (-9543765097/10000000000) (-4771431701/5000000000) pt76.1 hd8.1 (by norm_num)) (imul_nx (-41047147/10000000000) (41047147/10000000000) pt76.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-779312499/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356823211/1250000000) := sin_encl2 _ (7055/2048) (iadd (-779312499/2500000000) (-356823211/1250000000) (imul_py (-373257363/1250000000) (-149288839/500000000) pt76.2 hd8.1 (by norm_num)) (imul_nx (-32797773/2500000000) (32797773/2500000000) pt76.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2396203061/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1900363251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-779312499/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-356823211/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2975745097/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1427833257/5000000000) := imul_px (-2975745097/10000000000) (-1427833257/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-483897919/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1372663/16000000) := imul_px (-483897919/5000000000) (-1372663/16000000) hp8 hs8 (by norm_num)
  have hS8 : (-881738703/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-59964941/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (762666661/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1886501307/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp80 rp81 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61871646873235708649/2048000000000000000) := imul_nn (3863270113099763093/128000000000000000) (61871646873235708649/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1323545/262144) (1331175/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5185/1024) (3815/262144) (by norm_num) hx9
  have hc9r : (3302175081/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3575845711/10000000000) := cos_encl2 _ (5185/1024) (isub (3302175081/10000000000) (3575845711/10000000000) (imul_nn (3438828297/10000000000) (687838499/2000000000) pt79.1 hd9.1 (by norm_num)) (imul_nx (-4270413/312500000) (4270413/312500000) pt79.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9440043089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4669473553/5000000000) := sin_encl2 _ (5185/1024) (iadd (-9440043089/10000000000) (-4669473553/5000000000) (imul_py (-9389992279/10000000000) (-2347249479/2500000000) pt79.2 hd9.1 (by norm_num)) (imul_px (-5005081/1000000000) (5005081/1000000000) pt79.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3302175081/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3575845711/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9440043089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4669473553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (927103881/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1039004789/10000000000) := imul_nn (927103881/10000000000) (1039004789/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-685729389/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2621960949/10000000000) := imul_px (-685729389/2500000000) (-2621960949/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (22682589/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (919074907/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (9617159/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (230208333/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32419246816822229571/1024000000000000000) := imul_nn (1619408095902054263/51200000000000000) (32419246816822229571/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (255745/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (117/512) (16129/1048576) (by norm_num) hx10
  have hc10r : (303251259/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9774881991/10000000000) := cos_encl2 _ (117/512) (isub (303251259/312500000) (9774881991/10000000000) (imul_nn (1947777003/2000000000) (608752329/625000000) pt82.1 hd10.1 (by norm_num)) (imul_px (-34844727/10000000000) (34844727/10000000000) pt82.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2115232447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1207569651/5000000000) := sin_encl2 _ (117/512) (iadd (2115232447/10000000000) (1207569651/5000000000) (imul_nn (56626297/250000000) (2265319869/10000000000) pt82.2 hd10.1 (by norm_num)) (imul_px (-149819433/10000000000) (149819433/10000000000) pt82.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (303251259/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9774881991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2115232447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1207569651/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2563464757/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (83649193/312500000) := imul_nn (2563464757/10000000000) (83649193/312500000) hp10 hc10 (by norm_num)
  have hi10 : (111753943/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (66136681/1000000000) := imul_nn (111753943/2000000000) (66136681/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (521765987/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3595849083/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (866518803/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (72496339/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp86 rp87 h1 h2
  have hx11r : (8432198726792176661/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67522332986754446817/2048000000000000000) := imul_nn (8432198726792176661/256000000000000000) (67522332986754446817/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1596145/1048576) (1629455/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1575/1024) (16655/1048576) (by norm_num) hx11
  have hc11r : (84127409/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30362191/625000000) := cos_encl2 _ (1575/1024) (isub (84127409/5000000000) (30362191/625000000) (imul_nn (327004309/10000000000) (65409113/2000000000) pt85.1 hd11.1 (by norm_num)) (imul_px (-158749491/10000000000) (158749491/10000000000) pt85.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9988195273/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999845241/10000000000) := sin_encl2 _ (1575/1024) (iadd (9988195273/10000000000) (9999845241/10000000000) (imul_nn (2498347471/2500000000) (999465063/1000000000) pt85.2 hd11.1 (by norm_num)) (imul_px (-5194611/10000000000) (5194611/10000000000) pt85.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (84127409/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (30362191/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9988195273/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9999845241/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (8412829/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (31521727/2500000000) := imul_nn (8412829/2000000000) (31521727/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2497075013/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2595435149/10000000000) := imul_nn (2497075013/10000000000) (2595435149/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2071011/7812500) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3721935991/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (420449227/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (550980453/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp89 rp90 h1 h2
  have hx12r : (17476348467952414079/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (69972486351405437987/2048000000000000000) := imul_nn (17476348467952414079/512000000000000000) (69972486351405437987/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1424721/524288) (1441967/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5599/2048) (8623/524288) (by norm_num) hx12
  have hc12r : (-9245541783/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56961709/62500000) := cos_encl2 _ (5599/2048) (isub (-9245541783/10000000000) (-56961709/62500000) (imul_py (-4590164223/5000000000) (-9179086777/10000000000) pt88.1 hd12.1 (by norm_num)) (imul_px (-65213337/10000000000) (65213337/10000000000) pt88.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (762703539/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4116032941/10000000000) := sin_encl2 _ (5599/2048) (iadd (762703539/2000000000) (4116032941/10000000000) (imul_nn (158580287/400000000) (3965043461/10000000000) pt88.2 hd12.1 (by norm_num)) (imul_nx (-3774737/250000000) (3774737/250000000) pt88.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9245541783/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-56961709/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (762703539/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4116032941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-228503679/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-270838931/1250000000) := imul_px (-228503679/1000000000) (-270838931/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (906616983/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (1017278049/10000000000) := imul_nn (906616983/10000000000) (1017278049/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (36585729/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1555224543/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4270210799/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5425121673/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp92 rp93 h1 h2
  have hx13r : (18039288831020392767/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7222640895678456637/204800000000000000) := imul_nn (18039288831020392767/512000000000000000) (7222640895678456637/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4002473/1048576) (4037975/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (1963/512) (17751/1048576) (by norm_num) hx13
  have hc13r : (-3902641583/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7588041719/10000000000) := cos_encl2 _ (1963/512) (isub (-3902641583/5000000000) (-7588041719/10000000000) (imul_py (-769721391/1000000000) (-307844439/400000000) pt91.1 hd13.1 (by norm_num)) (imul_nx (-13508657/1250000000) (13508657/1250000000) pt91.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6514103271/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6252581303/10000000000) := sin_encl2 _ (1963/512) (iadd (-6514103271/10000000000) (-6252581303/10000000000) (imul_py (-1276759931/2000000000) (-6382884919/10000000000) pt91.2 hd13.1 (by norm_num)) (imul_nx (-1017997/78125000) (1017997/78125000) pt91.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3902641583/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7588041719/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6514103271/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6252581303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-28814817/156250000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-861193881/5000000000) := imul_px (-28814817/156250000) (-861193881/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1539082201/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-354813861/2500000000) := imul_px (-1539082201/10000000000) (-354813861/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-739145499/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-167163219/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1365564299/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4005866229/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (70521983/10000000000) (80844039/1250000000) hM hS13 (by norm_num)
  have e2 := imul_nn (37515678573/10000000000) (2753935233/500000000) hT hI13 (by norm_num)
  have e3 := icmul (-374592621/156250000) (-11195520453/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (3403068203/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (16667208033/5000000000) := iadd (3403068203/2500000000) (16667208033/5000000000) (iadd (9396550139/2500000000) (13931364243/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-20325779401/10000000000) (-1148104413/5000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-438141619/2500000000) (-1152194877/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-20008068613/10000000000) (-4612580193/2500000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (-90407969/1250000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (19464426263/10000000000) := isub (-90407969/1250000000) (19464426263/10000000000) (isub (-4793396131/2500000000) (-10872847/200000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (726632337/10000000000) (201703719/2500000000) hM hr13 (by norm_num)
  have u2 := imul_px (-21161628759/10000000000) (-19495358471/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-10217498211/5000000000) (-3737708719/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-25356138497/10000000000) (-23659283457/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (59874839/1000000000) (673348463/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-325368587/125000000) (-24258031847/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-259/1024) (-243/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-473255005479/2500000000) (-1889240150451/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4292602539/2500000000) (21483612061/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (325400411461/10000000000) (349100963257/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-1653252247/5000000000) (-4759609/19531250) hwi hi13 (by norm_num)
  have hZ := iadd (322093906967/10000000000) (346664043449/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-3961896641/10000000000) (-23104769/78125000) hwi hr13 (by norm_num)
  have g4 := imul_nx (53626287371/2000000000) (291351342187/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-73828309707/2500000000) (-271088847287/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1251062457/500000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (11443529921/2500000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2378179647/2500000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (15370710361/5000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1251062457/500000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2378179647/2500000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (9/16) (37/64) (28159/2048) (990985/4194304) (1251062457/500000000) (2378179647/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (28159/2048) ≤ t) (h4 : t ≤ (14093/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28159/2048) ≤ t ∧ t ≤ (14093/1024) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp59 rp60 h1 h2
  have hx2r : (9759165728680637613/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4884261607821916781/512000000000000000) := imul_nn (9759165728680637613/1024000000000000000) (4884261607821916781/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3404987/1048576) (3414853/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1665/512) (4933/1048576) (by norm_num) hx2
  have hc2r : (-2486086491/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9933873277/10000000000) := cos_encl2 _ (1665/512) (isub (-2486086491/2500000000) (-9933873277/10000000000) (imul_py (-1987832923/2000000000) (-4969527313/5000000000) pt94.1 hd2.1 (by norm_num)) (imul_nx (-5181349/10000000000) (5181349/10000000000) pt94.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1148124421/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13182439/125000000) := sin_encl2 _ (1665/512) (iadd (-1148124421/10000000000) (-13182439/125000000) (imul_py (-220273173/2000000000) (-275338419/2500000000) pt94.2 hd2.1 (by norm_num)) (imul_nx (-11689639/2500000000) (11689639/2500000000) pt94.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2486086491/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9933873277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1148124421/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-13182439/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6733594077/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-831755263/1250000000) := imul_px (-6733594077/10000000000) (-831755263/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-194356769/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-353201623/5000000000) := imul_px (-194356769/2500000000) (-353201623/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3266405923/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (418244737/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-194356769/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-353201623/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp62 rp63 h1 h2
  have hx3r : (15467911718289532651/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15482742984212202907/1024000000000000000) := imul_nn (15467911718289532651/1024000000000000000) (15482742984212202907/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2662345/1048576) (2677815/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5215/2048) (7735/1048576) (by norm_num) hx3
  have hc3r : (-2080422499/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4119372887/5000000000) := cos_encl2 _ (5215/2048) (isub (-2080422499/2500000000) (-4119372887/5000000000) (imul_py (-828033053/1000000000) (-207002631/250000000) pt95.1 hd3.1 (by norm_num)) (imul_px (-20679733/5000000000) (20679733/5000000000) pt95.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5545559051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2833937073/5000000000) := sin_encl2 _ (5215/2048) (iadd (5545559051/10000000000) (2833937073/5000000000) (imul_nn (1401660081/2500000000) (5606792873/10000000000) pt95.2 hd3.1 (by norm_num)) (imul_nx (-61081273/10000000000) (61081273/10000000000) pt95.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2080422499/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4119372887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5545559051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2833937073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4485707649/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4365411953/10000000000) := imul_px (-4485707649/10000000000) (-4365411953/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (293839019/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (381899987/1250000000) := imul_nn (293839019/1000000000) (381899987/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-609650863/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1019454057/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1080481557/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (46975933/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp65 rp66 h1 h2
  have hx4r : (19518331457374369161/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (976852321563757627/51200000000000000) := imul_nn (19518331457374369161/1024000000000000000) (976852321563757627/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (55269/262144) (60187/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (451/2048) (2459/262144) (by norm_num) hx4
  have hc4r : (1217198217/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1955799153/2000000000) := cos_encl2 _ (451/2048) (isub (1217198217/1250000000) (1955799153/2000000000) (imul_nn (1951615217/2000000000) (1219813177/1250000000) pt96.1 hd4.1 (by norm_num)) (imul_px (-20490349/10000000000) (20490349/10000000000) pt96.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1046379313/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2275930941/10000000000) := sin_encl2 _ (451/2048) (iadd (1046379313/5000000000) (2275930941/10000000000) (imul_nn (2184296731/10000000000) (546098209/2500000000) pt96.2 hd4.1 (by norm_num)) (imul_px (-18307621/2000000000) (18307621/2000000000) pt96.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1217198217/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1955799153/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1046379313/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2275930941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4369031949/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4483690813/10000000000) := imul_nn (4369031949/10000000000) (4483690813/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (469486459/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (260879821/2500000000) := imul_nn (469486459/5000000000) (260879821/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3149730223/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (866059189/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (96873001/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1696157967/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp68 rp69 h1 h2
  have hx5r : (45320162176205549553/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2268180849994631407/102400000000000000) := imul_nn (45320162176205549553/2048000000000000000) (2268180849994631407/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3438727/1048576) (3460985/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3369/1024) (11129/1048576) (by norm_num) hx5
  have hc5r : (-1238214747/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9873765999/10000000000) := cos_encl2 _ (3369/1024) (isub (-1238214747/1250000000) (-9873765999/10000000000) (imul_py (-1236252563/1250000000) (-9889463471/10000000000) pt97.1 hd5.1 (by norm_num)) (imul_nx (-245273/156250000) (245273/156250000) pt97.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1583985223/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1373967611/10000000000) := sin_encl2 _ (3369/1024) (iadd (-1583985223/10000000000) (-1373967611/10000000000) (imul_py (-1479018069/10000000000) (-295786953/2000000000) pt97.2 hd5.1 (by norm_num)) (imul_nx (-52483577/5000000000) (52483577/5000000000) pt97.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1238214747/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9873765999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1583985223/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1373967611/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2003020857/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-19469763/50000000) := imul_px (-2003020857/5000000000) (-19469763/50000000) hp5 hc5 (by norm_num)
  have hi5 : (-640590707/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-541856547/10000000000) := imul_px (-640590707/10000000000) (-541856547/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-856311491/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-107428961/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (98373813/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2850459387/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp71 rp72 h1 h2
  have hx6r : (50454154893966500239/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5050253239968704377/204800000000000000) := imul_nn (50454154893966500239/2048000000000000000) (5050253239968704377/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6066867/1048576) (6092109/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5937/1024) (12621/1048576) (by norm_num) hx6
  have hc6r : (4394201227/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1780268587/2000000000) := cos_encl2 _ (5937/1024) (isub (4394201227/5000000000) (1780268587/2000000000) (imul_nn (552784521/625000000) (8845193053/10000000000) pt98.1 hd6.1 (by norm_num)) (imul_nx (-28074941/5000000000) (28074941/5000000000) pt98.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4771499497/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1139558591/2500000000) := sin_encl2 _ (5937/1024) (iadd (-4771499497/10000000000) (-1139558591/2500000000) (imul_py (-4665035891/10000000000) (-466469797/1000000000) pt98.2 hd6.1 (by norm_num)) (imul_px (-53231803/5000000000) (53231803/5000000000) pt98.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4394201227/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1780268587/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4771499497/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1139558591/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (12476737/40000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (649793913/2000000000) := imul_nn (12476737/40000000) (649793913/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1741586271/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1617810849/10000000000) := imul_px (-1741586271/10000000000) (-1617810849/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2262872759/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2819253721/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (358879527/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (616324269/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp74 rp75 h1 h2
  have hx7r : (54794883887222258261/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6855927932662270743/256000000000000000) := imul_nn (54794883887222258261/2048000000000000000) (6855927932662270743/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (850539/524288) (864149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3349/2048) (6805/524288) (by norm_num) hx7
  have hc7r : (-193413769/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514549751/10000000000) := cos_encl2 _ (3349/2048) (isub (-193413769/2500000000) (-514549751/10000000000) (imul_py (-644129543/10000000000) (-161018821/2500000000) pt99.1 hd7.1 (by norm_num)) (imul_px (-129525533/10000000000) (129525533/10000000000) pt99.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9970032219/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987593779/10000000000) := sin_encl2 _ (3349/2048) (iadd (9970032219/10000000000) (9987593779/10000000000) (imul_nn (77956193/78125000) (4989616647/5000000000) pt99.2 hd7.1 (by norm_num)) (imul_nx (-1672097/2000000000) (1672097/2000000000) pt99.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-193413769/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514549751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9970032219/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9987593779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-129464279/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-167053233/10000000000) := imul_px (-129464279/5000000000) (-167053233/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3236861183/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (133706781/400000000) := imul_nn (3236861183/10000000000) (133706781/400000000) hp7 hs7 (by norm_num)
  have hS7 : (2003944201/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (331525061/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3954620237/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4575318063/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp77 rp78 h1 h2
  have hx8r : (58554994372136173259/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29305569646906485611/1024000000000000000) := imul_nn (58554994372136173259/2048000000000000000) (29305569646906485611/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (453293/131072) (456915/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7111/2048) (1811/131072) (by norm_num) hx8
  have hc8r : (-4751702641/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4706403539/5000000000) := cos_encl2 _ (7111/2048) (isub (-4751702641/5000000000) (-4706403539/5000000000) (imul_py (-4729278801/5000000000) (-4728827379/5000000000) pt100.1 hd8.1 (by norm_num)) (imul_nx (-140149/31250000) (140149/31250000) pt100.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3376559789/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3114875329/10000000000) := sin_encl2 _ (7111/2048) (iadd (-3376559789/10000000000) (-3114875329/10000000000) (imul_py (-3245872473/10000000000) (-649112529/2000000000) pt100.2 hd8.1 (by norm_num)) (imul_nx (-32671829/2500000000) (32671829/2500000000) pt100.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4751702641/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4706403539/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3376559789/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3114875329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-737617779/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2828915783/10000000000) := imul_px (-737617779/2500000000) (-2828915783/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-524151177/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-3656803/39062500) := imul_px (-524151177/5000000000) (-3656803/39062500) hp8 hs8 (by norm_num)
  have hS8 : (-189305383/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-35343059/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2906317883/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (727835299/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp80 rp81 h1 h2
  have hx9r : (15467911718296065539/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30965485968411905323/1024000000000000000) := imul_nn (15467911718296065539/512000000000000000) (30965485968411905323/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2662111/524288) (2677537/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10429/2048) (7713/524288) (by norm_num) hx9
  have hc9r : (3571214169/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1922432773/5000000000) := cos_encl2 _ (10429/2048) (isub (3571214169/10000000000) (1922432773/5000000000) (imul_nn (1853919609/5000000000) (3708240497/10000000000) pt101.1 hd9.1 (by norm_num)) (imul_nx (-136625049/10000000000) (136625049/10000000000) pt101.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9341584747/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4615736551/5000000000) := sin_encl2 _ (10429/2048) (iadd (-9341584747/10000000000) (-4615736551/5000000000) (imul_py (-9287031411/10000000000) (-4643013219/5000000000) pt101.2 hd9.1 (by norm_num)) (imul_px (-6819167/1250000000) (6819167/1250000000) pt101.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3571214169/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1922432773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9341584747/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4615736551/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (100263809/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1117171723/10000000000) := imul_nn (100263809/1000000000) (1117171723/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-542861861/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2591787029/10000000000) := imul_px (-542861861/2000000000) (-2591787029/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (2244447/400000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (235114107/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (96004289/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (523694733/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10r : (6483849363359298449/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16225165857788830617/512000000000000000) := imul_nn (6483849363359298449/204800000000000000) (16225165857788830617/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (127659/524288) (143701/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (265/1024) (8021/524288) (by norm_num) hx10
  have hc10r : (1925344637/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (970615707/1000000000) := cos_encl2 _ (265/1024) (isub (1925344637/2000000000) (970615707/1000000000) (imul_nn (386634979/400000000) (483350289/500000000) pt102.1 hd10.1 (by norm_num)) (imul_px (-3915129/1000000000) (3915129/1000000000) pt102.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (482181553/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2706995267/10000000000) := sin_encl2 _ (265/1024) (iadd (482181553/2000000000) (2706995267/10000000000) (imul_nn (2558801773/10000000000) (2559101259/10000000000) pt102.2 hd10.1 (by norm_num)) (imul_px (-18486751/1250000000) (18486751/1250000000) pt102.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1925344637/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (970615707/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (482181553/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2706995267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2543040309/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (3322443/12500000) := imul_nn (2543040309/10000000000) (3322443/12500000) hp10 hc10 (by norm_num)
  have hi10 : (636876693/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (741289259/10000000000) := imul_nn (636876693/10000000000) (741289259/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (649787871/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (899602707/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (828885271/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (71547149/400000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp86 rp87 h1 h2
  have hx11r : (33761166493351472003/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33793538079560013459/1024000000000000000) := imul_nn (33761166493351472003/1024000000000000000) (33793538079560013459/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (407361/262144) (415679/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (3215/2048) (4159/262144) (by norm_num) hx11
  have hc11r : (-148933331/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (21046783/1250000000) := cos_encl2 _ (3215/2048) (isub (-148933331/10000000000) (21046783/1250000000) (imul_nn (4859927/5000000000) (9721079/10000000000) pt103.1 hd11.1 (by norm_num)) (imul_px (-31730637/2000000000) (31730637/2000000000) pt103.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9998582503/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000029901/2000000000) := sin_encl2 _ (3215/2048) (iadd (9998582503/10000000000) (2000029901/2000000000) (imul_nn (2499684183/2500000000) (2499998819/2500000000) pt103.2 hd11.1 (by norm_num)) (imul_px (-154229/10000000000) (154229/10000000000) pt103.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-148933331/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (21046783/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9998582503/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000029901/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-38655279/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (349609/80000000) := imul_px (-38655279/10000000000) (349609/80000000) hp11 hc11 (by norm_num)
  have hi11 : (312458981/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (64887853/250000000) := imul_nn (312458981/1250000000) (64887853/250000000) hp11 hs11 (by norm_num)
  have hS11 : (512099241/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3642111953/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3328557119/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (876838569/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp89 rp90 h1 h2
  have hx12r : (69972486351353907017/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35019789415474869049/1024000000000000000) := imul_nn (69972486351353907017/2048000000000000000) (35019789415474869049/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2883699/1048576) (2918285/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2833/1024) (17293/1048576) (by norm_num) hx12
  have hc12r : (-4682756373/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9243439539/10000000000) := cos_encl2 _ (2833/1024) (isub (-4682756373/5000000000) (-9243439539/10000000000) (imul_py (-186102177/200000000) (-1860768687/2000000000) pt104.1 hd12.1 (by norm_num)) (imul_px (-7550487/1250000000) (7550487/1250000000) pt104.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (109646421/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (152644049/400000000) := sin_encl2 _ (2833/1024) (iadd (109646421/312500000) (152644049/400000000) (imul_nn (228884019/625000000) (3662642393/10000000000) pt104.2 hd12.1 (by norm_num)) (imul_nx (-9591177/625000000) (9591177/625000000) pt104.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4682756373/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9243439539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (109646421/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (152644049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2314687629/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2197514197/10000000000) := imul_px (-2314687629/10000000000) (-2197514197/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (834146867/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (14736717/156250000) := imul_nn (834146867/10000000000) (14736717/156250000) hp12 hs12 (by norm_num)
  have hS12 : (3840759/156250000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (361149439/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2081351993/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5327342733/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp92 rp93 h1 h2
  have hx13r : (72226408956733007241/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3614783129471802599/102400000000000000) := imul_nn (72226408956733007241/2048000000000000000) (3614783129471802599/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (504713/131072) (509175/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7921/2048) (2231/131072) (by norm_num) hx13
  have hc13r : (-1897704657/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7363712589/10000000000) := cos_encl2 _ (7921/2048) (isub (-1897704657/2500000000) (-7363712589/10000000000) (imul_py (-1869451807/2500000000) (-7476723989/10000000000) pt105.1 hd13.1 (by norm_num)) (imul_nx (-565057/50000000) (565057/50000000) pt105.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6766738837/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25434433/39062500) := sin_encl2 _ (7921/2048) (iadd (-6766738837/10000000000) (-25434433/39062500) (imul_py (-331972887/500000000) (-1327699189/2000000000) pt105.2 hd13.1 (by norm_num)) (imul_nx (-127281097/10000000000) (127281097/10000000000) pt105.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1897704657/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7363712589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6766738837/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-25434433/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-358695383/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-835733969/5000000000) := imul_px (-358695383/2000000000) (-835733969/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1598772213/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-184745241/1250000000) := imul_px (-1598772213/10000000000) (-184745241/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1547668339/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-113435091/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2563931773/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (769876161/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp107 rp108 h1 h2
  have hx14r : (928915191807620461/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4649029368285053767/128000000000000000) := imul_nn (928915191807620461/25600000000000000) (4649029368285053767/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5106347/1048576) (5142869/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10009/2048) (18261/1048576) (by norm_num) hx14
  have hc14r : (783764897/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1910785747/10000000000) := cos_encl2 _ (10009/2048) (isub (783764897/5000000000) (1910785747/10000000000) (imul_nn (347805179/2000000000) (869644823/5000000000) pt106.1 hd14.1 (by norm_num)) (imul_nx (-171496101/10000000000) (171496101/10000000000) pt106.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-4938935913/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-613487431/625000000) := sin_encl2 _ (10009/2048) (iadd (-4938935913/5000000000) (-613487431/625000000) (imul_py (-1969516403/2000000000) (-9846088707/10000000000) pt106.2 hd14.1 (by norm_num)) (imul_px (-30289811/10000000000) (30289811/10000000000) pt106.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (783764897/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (1910785747/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-4938935913/5000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-613487431/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (170443429/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (433027313/10000000000) := imul_nn (170443429/5000000000) (433027313/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1119274701/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1067308851/5000000000) := imul_px (-1119274701/5000000000) (-1067308851/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1206781481/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (206157131/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (325382371/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1714763103/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-18038749/2000000000) (263983449/5000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (4473848723/10000000000) (589994053/250000000) hT hI14 (by norm_num)
  have e3 := icmul (1193104003/2500000000) (3031191191/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (915607099/1000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (150950557/50000000) := iadd (915607099/1000000000) (150950557/50000000) (iadd (2191827489/5000000000) (12063864509/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2076070729/1250000000) (2837277781/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-375104429/5000000000) (-137270687/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-7834922907/2500000000) (-7471161957/2500000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (13413352683/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (34927178267/10000000000) := isub (13413352683/10000000000) (34927178267/10000000000) (isub (-3294259029/2000000000) (3587486639/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-3788989/200000000) (-143811643/10000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-15404236681/5000000000) (-7337487777/2500000000) hT hi14 (by norm_num)
  have hY := iadd (-7749480703/2500000000) (-29493762751/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (585878481/1250000000) (5959622971/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (900541843/10000000000) (244841341/2500000000) hM hi14 (by norm_num)
  have hYI := isub (926915621/2500000000) (632385141/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-259/1024) (-243/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1896647119523/10000000000) (-378572754383/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1074180603/625000000) (10752105713/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-20532500147/2500000000) (-64525238383/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-4813823963/10000000000) (-229296493/625000000) hwi hi14 (by norm_num)
  have hZ := iadd (-86943824551/10000000000) (-68193982271/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (585878481/10000000000) (93119109/1000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (808108103/20000000) (212286913761/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-423987949041/10000000000) (-40312286041/1000000000) g3 g4 (by norm_num)
  have hPR2 : (23385429599/10000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (9056631249/2000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (8360074327/10000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (3067380619/1000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (23385429599/10000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (8360074327/10000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (9/16) (37/64) (14093/1024) (3802097/16777216) (23385429599/10000000000) (8360074327/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (28159/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (28159/2048) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp109 rp110 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9759165728706262303/1024000000000000000) := imul_nn (2437452060435772731/256000000000000000) (9759165728706262303/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1697697/524288) (1702495/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6641/2048) (2399/524288) (by norm_num) hx2
  have hc2r : (-1244196489/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4972116461/5000000000) := cos_encl2 _ (6641/2048) (isub (-1244196489/1250000000) (-4972116461/5000000000) (imul_py (-4974477247/5000000000) (-497442517/500000000) pt58.1 hd2.1 (by norm_num)) (imul_nx (-2308709/5000000000) (2308709/5000000000) pt58.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1054634469/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-192715291/2000000000) := sin_encl2 _ (6641/2048) (iadd (-1054634469/10000000000) (-192715291/2000000000) (imul_py (-201822149/2000000000) (-1009100179/10000000000) pt58.2 hd2.1 (by norm_num)) (imul_nx (-11380931/2500000000) (11380931/2500000000) pt58.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1244196489/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4972116461/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1054634469/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-192715291/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6667239879/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6589229323/10000000000) := imul_px (-6667239879/10000000000) (-6589229323/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-353214959/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-638483257/10000000000) := imul_px (-353214959/5000000000) (-638483257/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3332760121/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3410770677/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-353214959/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-638483257/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp111 rp112 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30935823436630342841/2048000000000000000) := imul_nn (3863270113098131437/256000000000000000) (30935823436630342841/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323545/524288) (1331175/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5185/2048) (3815/524288) (by norm_num) hx3
  have hc3r : (-4119495281/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8155421113/10000000000) := cos_encl2 _ (5185/2048) (isub (-4119495281/5000000000) (-8155421113/10000000000) (imul_py (-4098657173/5000000000) (-8197097329/10000000000) pt61.1 hd3.1 (by norm_num)) (imul_px (-5209527/1250000000) (5209527/1250000000) pt61.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (566768123/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5787128953/10000000000) := sin_encl2 _ (5185/2048) (iadd (566768123/1000000000) (5787128953/10000000000) (imul_nn (1431832319/2500000000) (5727480907/10000000000) pt61.2 hd3.1 (by norm_num)) (imul_nx (-29824023/5000000000) (29824023/5000000000) pt61.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4119495281/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8155421113/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (566768123/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (5787128953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4365544113/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1061929149/2500000000) := imul_px (-4365544113/10000000000) (-1061929149/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2951987799/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3066391027/10000000000) := imul_nn (2951987799/10000000000) (3066391027/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-129097999/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-836945919/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2245557881/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (242790777/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp113 rp114 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1951833145740002201/102400000000000000) := imul_nn (4874904120874815807/256000000000000000) (1951833145740002201/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (12647/65536) (13849/65536) hx4r (by norm_num)
  have hd4 := dtrig _ (207/1024) (601/65536) (by norm_num) hx4
  have hc4r : (1955510171/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907393483/5000000000) := cos_encl2 _ (207/1024) (isub (1955510171/2000000000) (4907393483/5000000000) (imul_nn (153061921/156250000) (9796374877/10000000000) pt64.1 hd4.1 (by norm_num)) (imul_px (-18412089/10000000000) (18412089/10000000000) pt64.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917822427/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2097582797/10000000000) := sin_encl2 _ (207/1024) (iadd (1917822427/10000000000) (2097582797/10000000000) (imul_nn (2007660399/10000000000) (80309793/400000000) pt64.2 hd4.1 (by norm_num)) (imul_px (-22459493/2500000000) (22459493/2500000000) pt64.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1955510171/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4907393483/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917822427/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2097582797/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (536619971/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (44036733/100000000) := imul_nn (536619971/1250000000) (44036733/100000000) hp4 hc4 (by norm_num)
  have hi4 : (842044663/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (941138039/10000000000) := imul_nn (842044663/10000000000) (941138039/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (101880493/312500000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3566727381/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (192975159/625000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3369045809/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp115 rp116 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4532016217625688341/204800000000000000) := imul_nn (11319176838142463511/512000000000000000) (4532016217625688341/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (106765/32768) (107475/32768) hx5r (by norm_num)
  have hd5 := dtrig _ (6695/2048) (355/32768) (by norm_num) hx5
  have hc5r : (-2483165563/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9904539589/10000000000) := cos_encl2 _ (6695/2048) (isub (-2483165563/2500000000) (-9904539589/10000000000) (imul_py (-4959445983/5000000000) (-79346479/80000000) pt67.1 hd5.1 (by norm_num)) (imul_nx (-6885143/5000000000) (6885143/5000000000) pt67.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-344628559/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-232704449/2000000000) := sin_encl2 _ (6695/2048) (iadd (-344628559/2500000000) (-232704449/2000000000) (imul_py (-1271055537/10000000000) (-79436309/625000000) pt67.2 hd5.1 (by norm_num)) (imul_nx (-107458699/10000000000) (107458699/10000000000) pt67.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2483165563/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9904539589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-344628559/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-232704449/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-122411959/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3809085043/10000000000) := imul_px (-122411959/312500000) (-3809085043/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-543650027/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-447467057/10000000000) := imul_px (-543650027/10000000000) (-447467057/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-10265733/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-121178831/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2543952517/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (11412417/39062500) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp117 rp118 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10090830978803572451/409600000000000000) := imul_nn (12601444347074341993/512000000000000000) (10090830978803572451/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1510621/262144) (1516835/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5913/1024) (3107/262144) (by norm_num) hx6
  have hc6r : (4337545329/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8791169903/10000000000) := cos_encl2 _ (5913/1024) (isub (4337545329/5000000000) (8791169903/10000000000) (imul_nn (873282357/1000000000) (8733436991/10000000000) pt70.1 hd6.1 (by norm_num)) (imul_nx (-3608307/625000000) (3608307/625000000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4974555897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4767191753/10000000000) := sin_encl2 _ (5913/1024) (iadd (-4974555897/10000000000) (-4767191753/10000000000) (imul_py (-1217761223/2500000000) (-2435351379/5000000000) pt70.2 hd6.1 (by norm_num)) (imul_px (-20702201/2000000000) (20702201/2000000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4337545329/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8791169903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4974555897/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4767191753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (598792789/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (624033819/2000000000) := imul_nn (598792789/2000000000) (624033819/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1765573381/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1645262371/10000000000) := imul_px (-1765573381/10000000000) (-1645262371/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2336957033/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2877811433/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (6081087/78125000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1276316381/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp119 rp120 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13698720971818412109/512000000000000000) := imul_nn (13685586078299447507/512000000000000000) (13698720971818412109/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (209311/131072) (212705/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3297/2048) (1697/131072) (by norm_num) hx7
  have hc7r : (-103988443/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-65291351/2500000000) := cos_encl2 _ (3297/2048) (isub (-103988443/2000000000) (-65291351/2500000000) (imul_py (-195285089/5000000000) (-390537441/10000000000) pt73.1 hd7.1 (by norm_num)) (imul_px (-129372037/10000000000) (129372037/10000000000) pt73.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4993237797/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9997426581/10000000000) := sin_encl2 _ (3297/2048) (iadd (4993237797/5000000000) (9997426581/10000000000) (imul_nn (9991532339/10000000000) (2498092459/2500000000) pt73.2 hd7.1 (by norm_num)) (imul_nx (-1011349/2000000000) (1011349/2000000000) pt73.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-103988443/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-65291351/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4993237797/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9997426581/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-168804101/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-82250491/10000000000) := imul_px (-168804101/10000000000) (-82250491/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1572552333/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3245757991/10000000000) := imul_nn (1572552333/5000000000) (3245757991/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (542038233/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1397780471/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1961741901/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1130518593/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp121 rp122 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58554994372187591593/2048000000000000000) := imul_nn (14624712362627710733/512000000000000000) (58554994372187591593/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1798873/524288) (1813287/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7055/2048) (7207/524288) (by norm_num) hx8
  have hc8r : (-2396203061/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1900363251/2000000000) := cos_encl2 _ (7055/2048) (isub (-2396203061/2500000000) (-1900363251/2000000000) (imul_py (-9543765097/10000000000) (-4771431701/5000000000) pt76.1 hd8.1 (by norm_num)) (imul_nx (-41047147/10000000000) (41047147/10000000000) pt76.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-779312499/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356823211/1250000000) := sin_encl2 _ (7055/2048) (iadd (-779312499/2500000000) (-356823211/1250000000) (imul_py (-373257363/1250000000) (-149288839/500000000) pt76.2 hd8.1 (by norm_num)) (imul_nx (-32797773/2500000000) (32797773/2500000000) pt76.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2396203061/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1900363251/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-779312499/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-356823211/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-360076613/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1382186671/5000000000) := imul_px (-360076613/1250000000) (-1382186671/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-468428089/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-2076219/25000000) := imul_px (-468428089/5000000000) (-2076219/25000000) hp8 hs8 (by norm_num)
  have hS8 : (-178114993/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (77969/25000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (373328453/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (922896693/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp123 rp124 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61871646873235708649/2048000000000000000) := imul_nn (3863270113099763093/128000000000000000) (61871646873235708649/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1323545/262144) (1331175/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5185/1024) (3815/262144) (by norm_num) hx9
  have hc9r : (3302175081/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3575845711/10000000000) := cos_encl2 _ (5185/1024) (isub (3302175081/10000000000) (3575845711/10000000000) (imul_nn (3438828297/10000000000) (687838499/2000000000) pt79.1 hd9.1 (by norm_num)) (imul_nx (-4270413/312500000) (4270413/312500000) pt79.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9440043089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4669473553/5000000000) := sin_encl2 _ (5185/1024) (iadd (-9440043089/10000000000) (-4669473553/5000000000) (imul_py (-9389992279/10000000000) (-2347249479/2500000000) pt79.2 hd9.1 (by norm_num)) (imul_px (-5005081/1000000000) (5005081/1000000000) pt79.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3302175081/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3575845711/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9440043089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4669473553/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (895815009/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (31373109/312500000) := imul_nn (895815009/10000000000) (31373109/312500000) hp9 hc9 (by norm_num)
  have hi9 : (-2650347019/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2533472267/10000000000) := imul_px (-2650347019/10000000000) (-2533472267/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (183355037/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (64695443/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (67256121/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (231622901/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp125 rp126 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32419246816822229571/1024000000000000000) := imul_nn (1619408095902054263/51200000000000000) (32419246816822229571/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (255745/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (117/512) (16129/1048576) (by norm_num) hx10
  have hc10r : (303251259/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9774881991/10000000000) := cos_encl2 _ (117/512) (isub (303251259/312500000) (9774881991/10000000000) (imul_nn (1947777003/2000000000) (608752329/625000000) pt82.1 hd10.1 (by norm_num)) (imul_px (-34844727/10000000000) (34844727/10000000000) pt82.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2115232447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1207569651/5000000000) := sin_encl2 _ (117/512) (iadd (2115232447/10000000000) (1207569651/5000000000) (imul_nn (56626297/250000000) (2265319869/10000000000) pt82.2 hd10.1 (by norm_num)) (imul_px (-149819433/10000000000) (149819433/10000000000) pt82.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (303251259/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9774881991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2115232447/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1207569651/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1236437993/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2582181547/10000000000) := imul_nn (1236437993/5000000000) (2582181547/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (539023681/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (159498809/2500000000) := imul_nn (539023681/10000000000) (159498809/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2656231023/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (723461727/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (437652143/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1796109741/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp127 rp128 h1 h2
  have hx11r : (8432198726792176661/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67522332986754446817/2048000000000000000) := imul_nn (8432198726792176661/256000000000000000) (67522332986754446817/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1596145/1048576) (1629455/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1575/1024) (16655/1048576) (by norm_num) hx11
  have hc11r : (84127409/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30362191/625000000) := cos_encl2 _ (1575/1024) (isub (84127409/5000000000) (30362191/625000000) (imul_nn (327004309/10000000000) (65409113/2000000000) pt85.1 hd11.1 (by norm_num)) (imul_px (-158749491/10000000000) (158749491/10000000000) pt85.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9988195273/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9999845241/10000000000) := sin_encl2 _ (1575/1024) (iadd (9988195273/10000000000) (9999845241/10000000000) (imul_nn (2498347471/2500000000) (999465063/1000000000) pt85.2 hd11.1 (by norm_num)) (imul_px (-5194611/10000000000) (5194611/10000000000) pt85.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (84127409/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (30362191/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9988195273/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9999845241/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (5064661/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (121450183/10000000000) := imul_nn (5064661/1250000000) (121450183/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (150328009/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2499990517/10000000000) := imul_nn (150328009/625000000) (2499990517/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2696748311/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1869379409/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (328055243/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2148050129/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp129 rp130 h1 h2
  have hx12r : (17476348467952414079/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (69972486351405437987/2048000000000000000) := imul_nn (17476348467952414079/512000000000000000) (69972486351405437987/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1424721/524288) (1441967/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5599/2048) (8623/524288) (by norm_num) hx12
  have hc12r : (-9245541783/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-56961709/62500000) := cos_encl2 _ (5599/2048) (isub (-9245541783/10000000000) (-56961709/62500000) (imul_py (-4590164223/5000000000) (-9179086777/10000000000) pt88.1 hd12.1 (by norm_num)) (imul_px (-65213337/10000000000) (65213337/10000000000) pt88.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (762703539/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4116032941/10000000000) := sin_encl2 _ (5599/2048) (iadd (762703539/2000000000) (4116032941/10000000000) (imul_nn (158580287/400000000) (3965043461/10000000000) pt88.2 hd12.1 (by norm_num)) (imul_nx (-3774737/250000000) (3774737/250000000) pt88.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9245541783/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-56961709/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (762703539/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (4116032941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-68688023/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2084197651/10000000000) := imul_px (-68688023/312500000) (-2084197651/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (436045369/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (489268747/5000000000) := imul_nn (436045369/5000000000) (489268747/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (19949263/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1654561167/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (129770099/312500000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (659329719/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-698017993/10000000000) (-101304851/5000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (57042069141/10000000000) (4532730849/625000000) hT hI12 (by norm_num)
  have e3 := icmul (-206064069/78125000) (-6252592953/2500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (7491962579/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (4731071207/1000000000) := iadd (7491962579/2500000000) (4731071207/1000000000) (iadd (14086012787/2500000000) (36160541941/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (85634257/125000000) (5687352039/2500000000) hT hS12 (by norm_num)
  have f2 := imul_py (-1112618901/5000000000) (-1687011287/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (1308136107/1250000000) (1467806241/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-3204698081/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (7254778551/5000000000) := isub (-3204698081/10000000000) (7254778551/5000000000) (isub (8537751847/10000000000) (12487322979/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (169341059/2000000000) (927288311/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (11979324531/10000000000) (13454412741/10000000000) hT hi12 (by norm_num)
  have hY := iadd (6413014913/5000000000) (3595425263/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3022165687/1000000000) (-28629222811/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-206410253/5000000000) (-177143431/5000000000) hM hi12 (by norm_num)
  have hYI := isub (-3733421251/1250000000) (-5643280461/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-946497803927/5000000000) (-472303934097/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (4292602539/2000000000) (25780334473/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (393749900001/10000000000) (104020900681/2500000000) hw hr12 (by norm_num)
  have g2 := imul_nn (935884729/5000000000) (2522702389/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (395621669459/10000000000) (418606305113/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-708320083/1250000000) (-139791127/312500000) hwi hr12 (by norm_num)
  have g4 := imul_py (-185236717827/10000000000) (-82378377289/5000000000) hw hi12 (by norm_num)
  have hZI := isub (79545096957/5000000000) (180763401763/10000000000) g3 g4 (by norm_num)
  have hPR2 : (12762186247/5000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (43804685387/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3002074021/2500000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (7674635877/2500000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12762186247/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3002074021/2500000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (37/64) (19/32) (28159/2048) (1994291/8388608) (12762186247/5000000000) (3002074021/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (28159/2048) ≤ t) (h4 : t ≤ (14093/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28159/2048) ≤ t ∧ t ≤ (14093/1024) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp109 rp110 h1 h2
  have hx2r : (9759165728680637613/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4884261607821916781/512000000000000000) := imul_nn (9759165728680637613/1024000000000000000) (4884261607821916781/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3404987/1048576) (3414853/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1665/512) (4933/1048576) (by norm_num) hx2
  have hc2r : (-2486086491/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9933873277/10000000000) := cos_encl2 _ (1665/512) (isub (-2486086491/2500000000) (-9933873277/10000000000) (imul_py (-1987832923/2000000000) (-4969527313/5000000000) pt94.1 hd2.1 (by norm_num)) (imul_nx (-5181349/10000000000) (5181349/10000000000) pt94.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1148124421/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-13182439/125000000) := sin_encl2 _ (1665/512) (iadd (-1148124421/10000000000) (-13182439/125000000) (imul_py (-220273173/2000000000) (-275338419/2500000000) pt94.2 hd2.1 (by norm_num)) (imul_nx (-11689639/2500000000) (11689639/2500000000) pt94.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2486086491/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9933873277/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1148124421/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-13182439/125000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3330530013/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3291182417/5000000000) := imul_px (-3330530013/5000000000) (-3291182417/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-769052657/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-349396939/5000000000) := imul_px (-769052657/10000000000) (-349396939/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1669469987/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1708817583/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-769052657/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-349396939/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp111 rp112 h1 h2
  have hx3r : (15467911718289532651/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15482742984212202907/1024000000000000000) := imul_nn (15467911718289532651/1024000000000000000) (15482742984212202907/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2662345/1048576) (2677815/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5215/2048) (7735/1048576) (by norm_num) hx3
  have hc3r : (-2080422499/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4119372887/5000000000) := cos_encl2 _ (5215/2048) (isub (-2080422499/2500000000) (-4119372887/5000000000) (imul_py (-828033053/1000000000) (-207002631/250000000) pt95.1 hd3.1 (by norm_num)) (imul_px (-20679733/5000000000) (20679733/5000000000) pt95.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5545559051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2833937073/5000000000) := sin_encl2 _ (5215/2048) (iadd (5545559051/10000000000) (2833937073/5000000000) (imul_nn (1401660081/2500000000) (5606792873/10000000000) pt95.2 hd3.1 (by norm_num)) (imul_nx (-61081273/10000000000) (61081273/10000000000) pt95.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2080422499/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4119372887/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5545559051/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2833937073/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2204681781/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4291115893/10000000000) := imul_px (-2204681781/5000000000) (-4291115893/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1444190489/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (750800551/2500000000) := imul_nn (1444190489/5000000000) (750800551/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-267605897/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-873480727/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2119328321/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1152204163/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp113 rp114 h1 h2
  have hx4r : (19518331457374369161/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (976852321563757627/51200000000000000) := imul_nn (19518331457374369161/1024000000000000000) (976852321563757627/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (55269/262144) (60187/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (451/2048) (2459/262144) (by norm_num) hx4
  have hc4r : (1217198217/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1955799153/2000000000) := cos_encl2 _ (451/2048) (isub (1217198217/1250000000) (1955799153/2000000000) (imul_nn (1951615217/2000000000) (1219813177/1250000000) pt96.1 hd4.1 (by norm_num)) (imul_px (-20490349/10000000000) (20490349/10000000000) pt96.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1046379313/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2275930941/10000000000) := sin_encl2 _ (451/2048) (iadd (1046379313/5000000000) (2275930941/10000000000) (imul_nn (2184296731/10000000000) (546098209/2500000000) pt96.2 hd4.1 (by norm_num)) (imul_px (-18307621/2000000000) (18307621/2000000000) pt96.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1217198217/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1955799153/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1046379313/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2275930941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4275412567/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4387614597/10000000000) := imul_nn (4275412567/10000000000) (4387614597/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (918852657/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (40846353/400000000) := imul_nn (918852657/10000000000) (40846353/400000000) hp4 hs4 (by norm_num)
  have hS4 : (3204988979/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (351413387/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1519090489/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3325567151/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp115 rp116 h1 h2
  have hx5r : (45320162176205549553/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2268180849994631407/102400000000000000) := imul_nn (45320162176205549553/2048000000000000000) (2268180849994631407/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3438727/1048576) (3460985/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3369/1024) (11129/1048576) (by norm_num) hx5
  have hc5r : (-1238214747/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9873765999/10000000000) := cos_encl2 _ (3369/1024) (isub (-1238214747/1250000000) (-9873765999/10000000000) (imul_py (-1236252563/1250000000) (-9889463471/10000000000) pt97.1 hd5.1 (by norm_num)) (imul_nx (-245273/156250000) (245273/156250000) pt97.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1583985223/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1373967611/10000000000) := sin_encl2 _ (3369/1024) (iadd (-1583985223/10000000000) (-1373967611/10000000000) (imul_py (-1479018069/10000000000) (-295786953/2000000000) pt97.2 hd5.1 (by norm_num)) (imul_nx (-52483577/5000000000) (52483577/5000000000) pt97.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1238214747/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9873765999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1583985223/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1373967611/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3906556569/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-118664067/312500000) := imul_px (-3906556569/10000000000) (-118664067/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-624682421/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-132100019/2500000000) := imul_px (-624682421/10000000000) (-132100019/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-70156759/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-141558137/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2413498557/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (111886683/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp117 rp118 h1 h2
  have hx6r : (50454154893966500239/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5050253239968704377/204800000000000000) := imul_nn (50454154893966500239/2048000000000000000) (5050253239968704377/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6066867/1048576) (6092109/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5937/1024) (12621/1048576) (by norm_num) hx6
  have hc6r : (4394201227/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1780268587/2000000000) := cos_encl2 _ (5937/1024) (isub (4394201227/5000000000) (1780268587/2000000000) (imul_nn (552784521/625000000) (8845193053/10000000000) pt98.1 hd6.1 (by norm_num)) (imul_nx (-28074941/5000000000) (28074941/5000000000) pt98.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4771499497/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1139558591/2500000000) := sin_encl2 _ (5937/1024) (iadd (-4771499497/10000000000) (-1139558591/2500000000) (imul_py (-4665035891/10000000000) (-466469797/1000000000) pt98.2 hd6.1 (by norm_num)) (imul_px (-53231803/5000000000) (53231803/5000000000) pt98.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4394201227/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1780268587/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4771499497/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1139558591/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3033070329/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (789817949/2500000000) := imul_nn (3033070329/10000000000) (789817949/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1693504441/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-393286649/2500000000) := imul_px (-1693504441/10000000000) (-393286649/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2331502739/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1438077761/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (179998529/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1224020479/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp119 rp120 h1 h2
  have hx7r : (54794883887222258261/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6855927932662270743/256000000000000000) := imul_nn (54794883887222258261/2048000000000000000) (6855927932662270743/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (850539/524288) (864149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3349/2048) (6805/524288) (by norm_num) hx7
  have hc7r : (-193413769/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-514549751/10000000000) := cos_encl2 _ (3349/2048) (isub (-193413769/2500000000) (-514549751/10000000000) (imul_py (-644129543/10000000000) (-161018821/2500000000) pt99.1 hd7.1 (by norm_num)) (imul_px (-129525533/10000000000) (129525533/10000000000) pt99.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9970032219/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987593779/10000000000) := sin_encl2 _ (3349/2048) (iadd (9970032219/10000000000) (9987593779/10000000000) (imul_nn (77956193/78125000) (4989616647/5000000000) pt99.2 hd7.1 (by norm_num)) (imul_nx (-1672097/2000000000) (1672097/2000000000) pt99.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-193413769/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-514549751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9970032219/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9987593779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-251174353/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-32410089/2000000000) := imul_px (-251174353/10000000000) (-32410089/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3139926049/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (40532071/125000000) := imul_nn (3139926049/10000000000) (40532071/125000000) hp7 hs7 (by norm_num)
  have hS7 : (1040164193/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2714105077/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (771984033/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4466586159/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp121 rp122 h1 h2
  have hx8r : (58554994372136173259/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29305569646906485611/1024000000000000000) := imul_nn (58554994372136173259/2048000000000000000) (29305569646906485611/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (453293/131072) (456915/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7111/2048) (1811/131072) (by norm_num) hx8
  have hc8r : (-4751702641/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4706403539/5000000000) := cos_encl2 _ (7111/2048) (isub (-4751702641/5000000000) (-4706403539/5000000000) (imul_py (-4729278801/5000000000) (-4728827379/5000000000) pt100.1 hd8.1 (by norm_num)) (imul_nx (-140149/31250000) (140149/31250000) pt100.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3376559789/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3114875329/10000000000) := sin_encl2 _ (7111/2048) (iadd (-3376559789/10000000000) (-3114875329/10000000000) (imul_py (-3245872473/10000000000) (-649112529/2000000000) pt100.2 hd8.1 (by norm_num)) (imul_nx (-32671829/2500000000) (32671829/2500000000) pt100.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4751702641/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4706403539/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3376559789/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3114875329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-89254591/312500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2738477809/10000000000) := imul_px (-89254591/312500000) (-2738477809/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-507394483/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-906213937/10000000000) := imul_px (-507394483/5000000000) (-906213937/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-387909263/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-6093183/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2845131199/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1780186111/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp123 rp124 h1 h2
  have hx9r : (15467911718296065539/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30965485968411905323/1024000000000000000) := imul_nn (15467911718296065539/512000000000000000) (30965485968411905323/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2662111/524288) (2677537/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10429/2048) (7713/524288) (by norm_num) hx9
  have hc9r : (3571214169/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1922432773/5000000000) := cos_encl2 _ (10429/2048) (isub (3571214169/10000000000) (1922432773/5000000000) (imul_nn (1853919609/5000000000) (3708240497/10000000000) pt101.1 hd9.1 (by norm_num)) (imul_nx (-136625049/10000000000) (136625049/10000000000) pt101.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9341584747/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4615736551/5000000000) := sin_encl2 _ (10429/2048) (iadd (-9341584747/10000000000) (-4615736551/5000000000) (imul_py (-9287031411/10000000000) (-4643013219/5000000000) pt101.2 hd9.1 (by norm_num)) (imul_px (-6819167/1250000000) (6819167/1250000000) pt101.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3571214169/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1922432773/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9341584747/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4615736551/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (96880001/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (269867093/2500000000) := imul_nn (96880001/1000000000) (269867093/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2622704267/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-156519793/625000000) := imul_px (-2622704267/10000000000) (-156519793/625000000) hp9 hs9 (by norm_num)
  have hS9 : (48245371/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (26377391/250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (55606733/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (528027767/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp125 rp126 h1 h2
  have hx10r : (6483849363359298449/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16225165857788830617/512000000000000000) := imul_nn (6483849363359298449/204800000000000000) (16225165857788830617/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (127659/524288) (143701/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (265/1024) (8021/524288) (by norm_num) hx10
  have hc10r : (1925344637/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (970615707/1000000000) := cos_encl2 _ (265/1024) (isub (1925344637/2000000000) (970615707/1000000000) (imul_nn (386634979/400000000) (483350289/500000000) pt102.1 hd10.1 (by norm_num)) (imul_px (-3915129/1000000000) (3915129/1000000000) pt102.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (482181553/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2706995267/10000000000) := sin_encl2 _ (265/1024) (iadd (482181553/2000000000) (2706995267/10000000000) (imul_nn (2558801773/10000000000) (2559101259/10000000000) pt102.2 hd10.1 (by norm_num)) (imul_px (-18486751/1250000000) (18486751/1250000000) pt102.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1925344637/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (970615707/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (482181553/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2706995267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (490634661/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (256402683/1000000000) := imul_nn (490634661/2000000000) (256402683/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (307185241/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (715093363/10000000000) := imul_nn (307185241/5000000000) (715093363/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2646154789/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (361912247/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (418398707/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1771148897/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp127 rp128 h1 h2
  have hx11r : (33761166493351472003/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33793538079560013459/1024000000000000000) := imul_nn (33761166493351472003/1024000000000000000) (33793538079560013459/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (407361/262144) (415679/262144) hx11r (by norm_num)
  have hd11 := dtrig _ (3215/2048) (4159/262144) (by norm_num) hx11
  have hc11r : (-148933331/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (21046783/1250000000) := cos_encl2 _ (3215/2048) (isub (-148933331/10000000000) (21046783/1250000000) (imul_nn (4859927/5000000000) (9721079/10000000000) pt103.1 hd11.1 (by norm_num)) (imul_px (-31730637/2000000000) (31730637/2000000000) pt103.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9998582503/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000029901/2000000000) := sin_encl2 _ (3215/2048) (iadd (9998582503/10000000000) (2000029901/2000000000) (imul_nn (2499684183/2500000000) (2499998819/2500000000) pt103.2 hd11.1 (by norm_num)) (imul_px (-154229/10000000000) (154229/10000000000) pt103.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-148933331/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (21046783/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9998582503/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000029901/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-4654221/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (21047029/5000000000) := imul_px (-4654221/1250000000) (21047029/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2407749483/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2500066583/10000000000) := imul_nn (2407749483/10000000000) (2500066583/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2608921021/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (228826033/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3244546897/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (106780387/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp129 rp130 h1 h2
  have hx12r : (69972486351353907017/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35019789415474869049/1024000000000000000) := imul_nn (69972486351353907017/2048000000000000000) (35019789415474869049/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2883699/1048576) (2918285/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (2833/1024) (17293/1048576) (by norm_num) hx12
  have hc12r : (-4682756373/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9243439539/10000000000) := cos_encl2 _ (2833/1024) (isub (-4682756373/5000000000) (-9243439539/10000000000) (imul_py (-186102177/200000000) (-1860768687/2000000000) pt104.1 hd12.1 (by norm_num)) (imul_px (-7550487/1250000000) (7550487/1250000000) pt104.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (109646421/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (152644049/400000000) := sin_encl2 _ (2833/1024) (iadd (109646421/312500000) (152644049/400000000) (imul_nn (228884019/625000000) (3662642393/10000000000) pt104.2 hd12.1 (by norm_num)) (imul_nx (-9591177/625000000) (9591177/625000000) pt104.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4682756373/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9243439539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (109646421/312500000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (152644049/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1113269197/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2113827353/10000000000) := imul_px (-1113269197/5000000000) (-2113827353/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (401190233/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (226808081/2500000000) := imul_nn (401190233/5000000000) (226808081/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (382382627/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (61895567/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4046927363/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1294611951/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp131 rp132 h1 h2
  have hx13r : (72226408956733007241/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3614783129471802599/102400000000000000) := imul_nn (72226408956733007241/2048000000000000000) (3614783129471802599/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (504713/131072) (509175/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (7921/2048) (2231/131072) (by norm_num) hx13
  have hc13r : (-1897704657/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7363712589/10000000000) := cos_encl2 _ (7921/2048) (isub (-1897704657/2500000000) (-7363712589/10000000000) (imul_py (-1869451807/2500000000) (-7476723989/10000000000) pt105.1 hd13.1 (by norm_num)) (imul_nx (-565057/50000000) (565057/50000000) pt105.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6766738837/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-25434433/39062500) := sin_encl2 _ (7921/2048) (iadd (-6766738837/10000000000) (-25434433/39062500) (imul_py (-331972887/500000000) (-1327699189/2000000000) pt105.2 hd13.1 (by norm_num)) (imul_nx (-127281097/10000000000) (127281097/10000000000) pt105.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1897704657/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7363712589/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6766738837/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-25434433/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-430755087/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1605804587/10000000000) := imul_px (-430755087/2500000000) (-1605804587/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1535964601/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-141990043/1000000000) := imul_px (-1535964601/10000000000) (-141990043/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1340637721/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-14603853/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1255481381/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1879273687/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (23731261/10000000000) (565581539/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (34524511921/10000000000) (25863871163/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-5599816131/2500000000) (-20875459631/10000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (6074489329/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (15708932117/5000000000) := iadd (6074489329/5000000000) (15708932117/5000000000) (iadd (17274121591/5000000000) (10458664773/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-18450788479/10000000000) (-803183391/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-792818587/5000000000) (-510039311/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (-19967539813/10000000000) (-1845870559/1000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (1027995733/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (5187498399/2500000000) := isub (1027995733/10000000000) (5187498399/2500000000) (isub (-17430709857/10000000000) (782453783/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (652358113/10000000000) (72689921/1000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-4227802563/2000000000) (-19522937601/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-10243327351/5000000000) (-18796038391/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-23713404067/10000000000) (-11039514493/5000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (576834549/10000000000) (647985067/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-12180694567/5000000000) (-4531172707/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1896622705461/10000000000) (-473209839463/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1074180603/500000000) (25805053711/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (303953012329/10000000000) (326791951399/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-3963564903/10000000000) (-3050459/10000000) hwi hi13 (by norm_num)
  have hZ := iadd (149994723713/5000000000) (323741492399/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4446263263/10000000000) (-3449848279/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (268764341813/10000000000) (58262906741/2000000000) hw hi13 (by norm_num)
  have hZI := isub (-36970099621/1250000000) (-68053547523/2500000000) g3 g4 (by norm_num)
  have hPR2 : (23470007131/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (21868228781/5000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2092004991/2000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (15592862703/5000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (23470007131/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2092004991/2000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (37/64) (19/32) (14093/1024) (3808217/16777216) (23470007131/10000000000) (2092004991/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (14093/1024) ≤ t) (h4 : t ≤ (28213/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14093/1024) ≤ t ∧ t ≤ (28213/2048) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp59 rp60 h1 h2
  have hx2r : (4884261607809092151/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9777880702581404821/1024000000000000000) := imul_nn (4884261607809092151/512000000000000000) (9777880702581404821/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1707059/524288) (1712077/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3339/1024) (2509/524288) (by norm_num) hx2
  have hc2r : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4961649359/5000000000) := cos_encl2 _ (3339/1024) (isub (-1986957869/2000000000) (-4961649359/5000000000) (imul_py (-124113761/125000000) (-9928987183/10000000000) pt133.1 hd2.1 (by norm_num)) (imul_nx (-1137693/2000000000) (1137693/2000000000) pt133.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1141148441/10000000000) := sin_encl2 _ (3339/1024) (iadd (-309048557/2500000000) (-1141148441/10000000000) (imul_py (-1188678141/10000000000) (-74291533/625000000) pt133.2 hd2.1 (by norm_num)) (imul_nx (-47516087/10000000000) (47516087/10000000000) pt133.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4961649359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1141148441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-420445189/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6646958909/10000000000) := imul_px (-420445189/625000000) (-6646958909/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-837061599/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-47773723/625000000) := imul_px (-837061599/10000000000) (-47773723/625000000) hp2 hs2 (by norm_num)
  have hS2 : (204554811/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3353041091/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-837061599/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-47773723/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp62 rp63 h1 h2
  have hx3r : (7741371492093269777/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30995148500218468787/2048000000000000000) := imul_nn (7741371492093269777/512000000000000000) (30995148500218468787/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2677131/1048576) (2692725/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1311/512) (7797/1048576) (by norm_num) hx3
  have hc3r : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4158922371/5000000000) := cos_encl2 _ (1311/512) (isub (-839970579/1000000000) (-4158922371/5000000000) (imul_py (-835889081/1000000000) (-4179329861/5000000000) pt134.1 hd3.1 (by norm_num)) (imul_px (-2040749/500000000) (2040749/500000000) pt134.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2775569473/5000000000) := sin_encl2 _ (1311/512) (iadd (5426677141/10000000000) (2775569473/5000000000) (imul_nn (548883217/1000000000) (5488983917/10000000000) pt134.2 hd3.1 (by norm_num)) (imul_nx (-62155029/10000000000) (62155029/10000000000) pt134.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4158922371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2775569473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1131940283/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4407323621/10000000000) := imul_px (-1131940283/2500000000) (-4407323621/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2875398987/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (149613759/500000000) := imul_nn (2875398987/10000000000) (149613759/500000000) hp3 hs3 (by norm_num)
  have hS3 : (-313721039/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-105428253/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (509584347/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (556973903/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp65 rp66 h1 h2
  have hx4r : (9768523215624737547/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1955576140515028307/102400000000000000) := imul_nn (9768523215624737547/512000000000000000) (1955576140515028307/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (240741/1048576) (259995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (489/2048) (9627/1048576) (by norm_num) hx4
  have hc4r : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2434502759/2500000000) := cos_encl2 _ (489/2048) (isub (9694173967/10000000000) (2434502759/2500000000) (imul_nn (9715887751/10000000000) (2429074313/2500000000) pt135.1 hd4.1 (by norm_num)) (imul_px (-2714223/1250000000) (2714223/1250000000) pt135.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (613569501/2500000000) := sin_encl2 _ (489/2048) (iadd (2275767233/10000000000) (613569501/2500000000) (imul_nn (2364972779/10000000000) (1182536229/5000000000) pt135.2 hd4.1 (by norm_num)) (imul_px (-44602773/5000000000) (44602773/5000000000) pt135.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2434502759/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (613569501/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4349554081/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (178595969/400000000) := imul_nn (4349554081/10000000000) (178595969/400000000) hp4 hc4 (by norm_num)
  have hi4 : (1021084693/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (5626459/50000000) := imul_nn (1021084693/10000000000) (5626459/50000000) hp4 hs4 (by norm_num)
  have hS4 : (123786797/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (682123339/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3059422081/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (838296853/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp68 rp69 h1 h2
  have hx5r : (22681808499920622531/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4540707182352837287/204800000000000000) := imul_nn (22681808499920622531/1024000000000000000) (4540707182352837287/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3460511/1048576) (3483233/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6781/2048) (11361/1048576) (by norm_num) hx5
  have hc5r : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9837939921/10000000000) := cos_encl2 _ (6781/2048) (isub (-493753009/500000000) (-9837939921/10000000000) (imul_py (-394271573/400000000) (-1232026347/1250000000) pt136.1 hd5.1 (by norm_num)) (imul_nx (-3654171/2000000000) (3654171/2000000000) pt136.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1579434343/10000000000) := sin_encl2 _ (6781/2048) (iadd (-448280979/2500000000) (-1579434343/10000000000) (imul_py (-84316431/500000000) (-1686229639/10000000000) pt136.2 hd5.1 (by norm_num)) (imul_nx (-3337353/312500000) (3337353/312500000) pt136.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9837939921/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1579434343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3993643177/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3879823741/10000000000) := imul_px (-3993643177/10000000000) (-3879823741/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-72516997/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-622887201/10000000000) := imul_px (-72516997/1000000000) (-622887201/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-224743313/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-234603523/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2334252111/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2730300211/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp71 rp72 h1 h2
  have hx6r : (25251266199817816253/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10110181981071245057/409600000000000000) := imul_nn (25251266199817816253/1024000000000000000) (10110181981071245057/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3046051/524288) (3058525/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11923/2048) (6237/524288) (by norm_num) hx6
  have hc6r : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9007228159/10000000000) := cos_encl2 _ (11923/2048) (isub (8900669183/10000000000) (9007228159/10000000000) (imul_nn (8953631873/10000000000) (8954265469/10000000000) pt137.1 hd6.1 (by norm_num)) (imul_nx (-5296269/1000000000) (5296269/1000000000) pt137.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4345256593/10000000000) := sin_encl2 _ (11923/2048) (iadd (-2279306947/5000000000) (-4345256593/10000000000) (imul_py (-4452092757/10000000000) (-445177773/1000000000) pt137.2 hd6.1 (by norm_num)) (imul_px (-106521137/10000000000) (106521137/10000000000) pt137.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9007228159/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4345256593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1579515007/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1643808713/5000000000) := imul_nn (1579515007/5000000000) (1643808713/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-831941759/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-154222067/1000000000) := imul_px (-831941759/5000000000) (-154222067/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1130028381/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (140920519/500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (670368593/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1188079541/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp74 rp75 h1 h2
  have hx7r : (27423711730623363247/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13724990758830670863/512000000000000000) := imul_nn (27423711730623363247/1024000000000000000) (13724990758830670863/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (54009/32768) (54855/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1701/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-386749263/5000000000) := cos_encl2 _ (1701/1024) (isub (-515349833/5000000000) (-386749263/5000000000) (imul_py (-22553417/250000000) (-112757689/1250000000) pt138.1 hd7.1 (by norm_num)) (imul_px (-64281493/5000000000) (64281493/5000000000) pt138.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9970869963/10000000000) := sin_encl2 _ (1701/1024) (iadd (4973374453/5000000000) (9970869963/10000000000) (imul_nn (9958394531/10000000000) (4979612169/5000000000) pt138.2 hd7.1 (by norm_num)) (imul_nx (-18633/16000000) (18633/16000000) pt138.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-386749263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9970869963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-172478399/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-7847603/312500000) := imul_px (-172478399/5000000000) (-7847603/312500000) hp7 hc7 (by norm_num)
  have hi7 : (645860409/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1668536181/5000000000) := imul_nn (645860409/2000000000) (1668536181/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (478774991/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (641821771/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1949835319/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4525151903/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp77 rp78 h1 h2
  have hx8r : (29305569646880751793/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58667284215438350851/2048000000000000000) := imul_nn (29305569646880751793/1024000000000000000) (58667284215438350851/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1827471/524288) (1842033/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7167/2048) (7281/524288) (by norm_num) hx8
  have hc8r : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9316724191/10000000000) := cos_encl2 _ (7167/2048) (isub (-9414929749/10000000000) (-9316724191/10000000000) (imul_py (-4683139283/5000000000) (-4682687687/5000000000) pt139.1 hd8.1 (by norm_num)) (imul_nx (-48651183/10000000000) (48651183/10000000000) pt139.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-843212047/2500000000) := sin_encl2 _ (7167/2048) (iadd (-29066661/80000000) (-843212047/2500000000) (imul_py (-3503259317/10000000000) (-437865187/1250000000) pt139.2 hd8.1 (by norm_num)) (imul_nx (-32518327/2500000000) (32518327/2500000000) pt139.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9316724191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-843212047/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2923002593/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2800039127/10000000000) := imul_px (-2923002593/10000000000) (-2800039127/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-225604247/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1013672477/10000000000) := imul_px (-225604247/2000000000) (-1013672477/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1007902629/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-232752043/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2771649403/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1755739713/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp80 rp81 h1 h2
  have hx9r : (7741371492096539353/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61990297000411912643/2048000000000000000) := imul_nn (7741371492096539353/256000000000000000) (61990297000411912643/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5355065/1048576) (5385671/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10489/2048) (15303/1048576) (by norm_num) hx9
  have hc9r : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2056291757/5000000000) := cos_encl2 _ (10489/2048) (isub (76887507/200000000) (2056291757/5000000000) (imul_nn (3978267579/10000000000) (795738257/2000000000) pt140.1 hd9.1 (by norm_num)) (imul_nx (-133892229/10000000000) (133892229/10000000000) pt140.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9115379467/10000000000) := sin_encl2 _ (10489/2048) (iadd (-9232487149/10000000000) (-9115379467/10000000000) (imul_py (-9174421817/10000000000) (-9173444799/10000000000) pt140.2 hd9.1 (by norm_num)) (imul_px (-14516333/2500000000) (14516333/2500000000) pt140.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2056291757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9115379467/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1079329599/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (238992077/2000000000) := imul_nn (1079329599/10000000000) (238992077/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-670652423/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2559193101/10000000000) := imul_px (-670652423/2500000000) (-2559193101/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (7142697/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (481104171/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (89039711/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (38091453/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10r : (3245033171555189923/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32481416614333092897/1024000000000000000) := imul_nn (3245033171555189923/102400000000000000) (32481416614333092897/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (287149/1048576) (319059/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (37/128) (15955/1048576) (by norm_num) hx10
  have hc10r : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925697753/2000000000) := cos_encl2 _ (37/128) (isub (9540632339/10000000000) (1925697753/2000000000) (imul_nn (4792002879/5000000000) (4792557673/5000000000) pt141.1 hd10.1 (by norm_num)) (imul_px (-43373419/10000000000) (43373419/10000000000) pt141.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (599276673/2000000000) := sin_encl2 _ (37/128) (iadd (2704361571/10000000000) (599276673/2000000000) (imul_nn (712551869/2500000000) (142526873/500000000) pt141.2 hd10.1 (by norm_num)) (imul_px (-29169181/2000000000) (29169181/2000000000) pt141.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925697753/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (599276673/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (630074537/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (659171387/2500000000) := imul_nn (630074537/2500000000) (659171387/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (28575873/400000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (820535903/10000000000) := imul_nn (28575873/400000000) (820535903/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1295862559/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (359889389/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (100429567/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (443205557/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp86 rp87 h1 h2
  have hx11r : (16896769039767118681/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67651819331485607019/2048000000000000000) := imul_nn (16896769039767118681/512000000000000000) (67651819331485607019/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (12989/8192) (13251/8192) hx11r (by norm_num)
  have hd11 := dtrig _ (205/128) (131/8192) (by norm_num) hx11
  have hc11r : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18467179/1250000000) := cos_encl2 _ (205/128) (isub (-467449631/10000000000) (-18467179/1250000000) (imul_py (-153806599/5000000000) (-61514773/2000000000) pt142.1 hd11.1 (by norm_num)) (imul_px (-159836433/10000000000) (159836433/10000000000) pt142.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000037339/2000000000) := sin_encl2 _ (205/128) (iadd (1248633811/1250000000) (2000037339/2000000000) (imul_nn (2498497399/2500000000) (9995267587/10000000000) pt142.2 hd11.1 (by norm_num)) (imul_nx (-1229777/2500000000) (1229777/2500000000) pt142.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-18467179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000037339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-60662699/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-7386949/2000000000) := imul_px (-60662699/5000000000) (-7386949/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2497293819/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2595523773/10000000000) := imul_nn (2497293819/10000000000) (2595523773/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (61759993/250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (712391829/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (660146071/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4368346001/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp89 rp90 h1 h2
  have hx12r : (35019789415449078859/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70106671310494038209/2048000000000000000) := imul_nn (35019789415449078859/1024000000000000000) (70106671310494038209/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (729489/262144) (738159/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5733/2048) (4335/262144) (by norm_num) hx12
  have hc12r : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4681570359/5000000000) := cos_encl2 _ (5733/2048) (isub (-592214611/625000000) (-4681570359/5000000000) (imul_py (-588745703/625000000) (-4709321623/5000000000) pt143.1 hd12.1 (by norm_num)) (imul_px (-867227/156250000) (867227/156250000) pt143.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3512096389/10000000000) := sin_encl2 _ (5733/2048) (iadd (3200088079/10000000000) (3512096389/10000000000) (imul_nn (419482847/1250000000) (839080423/2500000000) pt143.2 hd12.1 (by norm_num)) (imul_nx (-155774697/10000000000) (155774697/10000000000) pt143.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4681570359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3512096389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-18734837/80000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2225971681/10000000000) := imul_px (-18734837/80000000) (-2225971681/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (190195407/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (173603011/2000000000) := imul_nn (190195407/2500000000) (173603011/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (25709019/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (166998433/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4061511983/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (163636283/312500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp92 rp93 h1 h2
  have hx13r : (36147831294692221707/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7236491622208753759/204800000000000000) := imul_nn (36147831294692221707/1024000000000000000) (7236491622208753759/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2036451/524288) (2054429/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (3995/1024) (8989/524288) (by norm_num) hx13
  have hc13r : (-921000231/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7130758987/10000000000) := cos_encl2 _ (3995/1024) (isub (-921000231/1250000000) (-7130758987/10000000000) (imul_py (-906239151/1250000000) (-7248847627/10000000000) pt144.1 hd13.1 (by norm_num)) (imul_nx (-369027/31250000) (369027/31250000) pt144.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7011880917/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6762266791/10000000000) := sin_encl2 _ (3995/1024) (iadd (-7011880917/10000000000) (-6762266791/10000000000) (imul_py (-6887580017/10000000000) (-6886567691/10000000000) pt144.2 hd13.1 (by norm_num)) (imul_nx (-1243009/100000000) (1243009/100000000) pt144.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-921000231/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7130758987/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7011880917/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6762266791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-348166433/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-161859047/1000000000) := imul_px (-348166433/2000000000) (-161859047/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-331338349/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1534947487/10000000000) := imul_px (-331338349/2000000000) (-1534947487/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-161228707/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-141301503/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1202410119/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3701413569/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp107 rp108 h1 h2
  have hx14r : (464902936828182647/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9306965555057562047/256000000000000000) := imul_nn (464902936828182647/12800000000000000) (9306965555057562047/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (642821/131072) (647419/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (315/64) (2299/131072) (by norm_num) hx14
  have hc14r : (1907686767/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (450227403/2000000000) := cos_encl2 _ (315/64) (isub (1907686767/10000000000) (450227403/2000000000) (imul_nn (415850389/2000000000) (2079571837/10000000000) pt145.1 hd14.1 (by norm_num)) (imul_nx (-85782589/5000000000) (85782589/5000000000) pt145.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-306807967/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2435849757/2500000000) := sin_encl2 _ (315/64) (iadd (-306807967/312500000) (-2435849757/2500000000) (imul_py (-9781379299/10000000000) (-9779874673/10000000000) pt145.2 hd14.1 (by norm_num)) (imul_px (-7295129/2000000000) (7295129/2000000000) pt145.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (1907686767/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (450227403/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-306807967/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2435849757/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (10371499/250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (63769827/1250000000) := imul_nn (10371499/250000000) (63769827/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1112474109/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-52971827/250000000) := imul_px (-1112474109/5000000000) (-52971827/250000000) hp14 hs14 (by norm_num)
  have hS14 : (-119742711/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (22755561/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (8993601/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1582540489/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-4977779/500000000) (523874361/10000000000) hM hS14 (by norm_num)
  have e2 := imul_nn (1237761903/5000000000) (21800886141/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (72600493/125000000) (446388789/625000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (4092003833/5000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (14733490563/5000000000) := iadd (4092003833/5000000000) (14733490563/5000000000) (iadd (1187984113/5000000000) (11162380251/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-16495610867/10000000000) (97961829/312500000) hT hS14 (by norm_num)
  have f2 := imul_py (-86545183/1250000000) (-18970877/2500000000) hM hI14 (by norm_num)
  have f3 := icmul (-7787318763/2500000000) (-370802789/125000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (13244495761/10000000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (8744103761/2500000000) := isub (13244495761/10000000000) (8744103761/2500000000) (isub (-16419727359/10000000000) (478392499/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-44638879/2000000000) (-35003809/2000000000) hM hr14 (by norm_num)
  have u2 := imul_px (-3831327153/1250000000) (-5832280921/2000000000) hT hi14 (by norm_num)
  have hY := iadd (-30873811619/10000000000) (-586728473/200000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2854795613/5000000000) (7027883317/10000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (44694979/500000000) (486707423/5000000000) hM hi14 (by norm_num)
  have hYI := isub (236808819/500000000) (6133983737/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-259/1024) (-243/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-237534711659/1250000000) (-948245434761/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (860168457/500000000) (2690601349/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-48472151901/5000000000) (-78677812627/10000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-2394579471/5000000000) (-145807023/400000000) hwi hi14 (by norm_num)
  have hZ := iadd (-12716682843/1250000000) (-41161494101/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (713698903/10000000000) (1098106769/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (401842344989/10000000000) (26425121671/625000000) hw hi14 (by norm_num)
  have hZI := isub (-422088247833/10000000000) (-20037211911/500000000) g3 g4 (by norm_num)
  have hPR2 : (4449332633/2000000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (888277383/200000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1533014769/2000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (7555736121/2500000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4449332633/2000000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1533014769/2000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (9/16) (37/64) (28213/2048) (3802097/16777216) (4449332633/2000000000) (1533014769/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (37/64)) (h3 : (28213/2048) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28213/2048) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-27/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11237943/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp59 rp60 h1 h2
  have hx2r : (9777880702555730991/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (9777880702555730991/1024000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (427999/131072) (429217/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6697/2048) (609/131072) (by norm_num) hx2
  have hc2r : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911588207/10000000000) := cos_encl2 _ (6697/2048) (isub (-4961798341/5000000000) (-9911588207/10000000000) (imul_py (-9917645971/10000000000) (-4958769459/5000000000) pt146.1 hd2.1 (by norm_num)) (imul_nx (-5950711/10000000000) (5950711/10000000000) pt146.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1234647149/10000000000) := sin_encl2 _ (6697/2048) (iadd (-1326821719/10000000000) (-1234647149/10000000000) (imul_py (-1280741347/10000000000) (-1280727521/10000000000) pt146.2 hd2.1 (by norm_num)) (imul_nx (-11520093/2500000000) (11520093/2500000000) pt146.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9911588207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1234647149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-41997151/62500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1327822963/2000000000) := imul_px (-41997151/62500000) (-1327822963/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-449214001/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-165401629/2000000000) := imul_px (-449214001/5000000000) (-165401629/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (20502849/62500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (672177037/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-449214001/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-165401629/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8889637/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp62 rp63 h1 h2
  have hx3r : (15497574250083546457/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (15497574250083546457/1024000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (336583/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2637/1024) (953/131072) (by norm_num) hx3
  have hc3r : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4199579137/5000000000) := cos_encl2 _ (2637/1024) (isub (-847741103/1000000000) (-4199579137/5000000000) (imul_py (-527399761/625000000) (-1054771641/1250000000) pt147.1 hd3.1 (by norm_num)) (imul_px (-19507427/5000000000) (19507427/5000000000) pt147.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2713654357/5000000000) := sin_encl2 _ (2637/1024) (iadd (1326114719/2500000000) (2713654357/5000000000) (imul_nn (5365812877/10000000000) (5365954713/10000000000) pt147.2 hd3.1 (by norm_num)) (imul_nx (-61354001/10000000000) (61354001/10000000000) pt147.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4199579137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2713654357/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2284823607/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2225204353/5000000000) := imul_px (-2284823607/5000000000) (-2225204353/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (281063997/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (731381493/2500000000) := imul_nn (281063997/1000000000) (731381493/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-644595687/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1089523521/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3734789/19531250) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2098517827/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7527553/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp65 rp66 h1 h2
  have hx4r : (19555761405124581027/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (19555761405124581027/1024000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (64887/262144) (69769/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (263/1024) (2441/262144) (by norm_num) hx4
  have hc4r : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (605977453/625000000) := cos_encl2 _ (263/1024) (isub (9647912603/10000000000) (605977453/625000000) (imul_nn (9671566267/10000000000) (604499099/625000000) pt148.1 hd4.1 (by norm_num)) (imul_px (-739177/312500000) (739177/312500000) pt148.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (657569479/2500000000) := sin_encl2 _ (263/1024) (iadd (2450042993/10000000000) (657569479/2500000000) (imul_nn (254010539/1000000000) (2540215519/10000000000) pt148.2 hd4.1 (by norm_num)) (imul_px (-90062397/10000000000) (90062397/10000000000) pt148.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (605977453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (657569479/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (865759533/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1111367917/2500000000) := imul_nn (865759533/2000000000) (1111367917/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (6870489/62500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (602994071/5000000000) := imul_nn (6870489/62500000) (602994071/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3039606291/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3355948147/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (94109069/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3304505969/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6616491/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp68 rp69 h1 h2
  have hx5r : (45407071823476940571/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (45407071823476940571/2048000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1741613/524288) (1752787/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6825/2048) (5587/524288) (by norm_num) hx5
  have hc5r : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898753853/5000000000) := cos_encl2 _ (6825/2048) (isub (-4919255053/5000000000) (-4898753853/5000000000) (imul_py (-9818287643/10000000000) (-9817730169/10000000000) pt149.1 hd5.1 (by norm_num)) (imul_nx (-20222463/10000000000) (20222463/10000000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1792955189/10000000000) := sin_encl2 _ (6825/2048) (iadd (-2002317293/10000000000) (-1792955189/10000000000) (imul_py (-474422529/2500000000) (-948791183/5000000000) pt149.2 hd5.1 (by norm_num)) (imul_nx (-104627177/10000000000) (104627177/10000000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4898753853/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1792955189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1989430851/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3863878343/10000000000) := imul_px (-1989430851/5000000000) (-3863878343/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-809771349/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-88386773/1250000000) := imul_px (-809771349/10000000000) (-88386773/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-939255411/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-126982549/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2201718859/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (519482357/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (2977289/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp71 rp72 h1 h2
  have hx6r : (50550909905304764773/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (50550909905304764773/2048000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (382291/65536) (383853/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (11971/2048) (781/65536) (by norm_num) hx6
  have hc6r : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1821336671/2000000000) := cos_encl2 _ (11971/2048) (isub (225123969/250000000) (1821336671/2000000000) (imul_nn (2263874881/2500000000) (9056142591/10000000000) pt150.1 hd6.1 (by norm_num)) (imul_nx (-12635191/2500000000) (12635191/2500000000) pt150.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1033199847/2500000000) := sin_encl2 _ (11971/2048) (iadd (-543618339/1250000000) (-1033199847/2500000000) (imul_py (-2120511813/5000000000) (-2120361237/5000000000) pt150.2 hd6.1 (by norm_num)) (imul_px (-53961543/5000000000) (53961543/5000000000) pt150.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1821336671/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1033199847/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3196044523/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3323918343/10000000000) := imul_nn (3196044523/10000000000) (3323918343/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-793677741/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1466815251/10000000000) := imul_px (-793677741/5000000000) (-1466815251/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (282098639/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2815988147/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (614363377/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (565298267/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5446875/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5615035/16777216) := rpow_mid 7 (by norm_num) rp74 rp75 h1 h2
  have hx7r : (54899963035271194727/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (54899963035271194727/2048000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (877399/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1727/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1025286017/10000000000) := cos_encl2 _ (1727/1024) (isub (-256799093/2000000000) (-1025286017/10000000000) (imul_py (-57734483/500000000) (-577295911/5000000000) pt151.1 hd7.1 (by norm_num)) (imul_px (-25861161/2000000000) (25861161/2000000000) pt151.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9948142233/10000000000) := sin_encl2 _ (1727/1024) (iadd (99172379/100000000) (9948142233/10000000000) (imul_nn (9932269251/10000000000) (4966555441/5000000000) pt151.2 hd7.1 (by norm_num)) (imul_nx (-15031351/10000000000) (15031351/10000000000) pt151.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1025286017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9948142233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-85946077/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-332868383/10000000000) := imul_px (-85946077/2000000000) (-332868383/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (321972103/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (832366449/2500000000) := imul_nn (321972103/1000000000) (832366449/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1827058727/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (620779941/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3834084407/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (446006233/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (157569/524288) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1302183/4194304) := rpow_mid 8 (by norm_num) rp77 rp78 h1 h2
  have hx8r : (58667284215386833913/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (58667284215386833913/2048000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3684057/1048576) (3713319/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (903/256) (14631/1048576) (by norm_num) hx8
  have hc8r : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9211759307/10000000000) := cos_encl2 _ (903/256) (isub (-9317660569/10000000000) (-9211759307/10000000000) (imul_py (-4632580451/5000000000) (-4632129487/5000000000) pt152.1 hd8.1 (by norm_num)) (imul_nx (-52499667/10000000000) (52499667/10000000000) pt152.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3632906461/10000000000) := sin_encl2 _ (903/256) (iadd (-486478773/1250000000) (-3632906461/10000000000) (imul_py (-1881275729/5000000000) (-3762185187/10000000000) pt152.2 hd8.1 (by norm_num)) (imul_nx (-64639363/5000000000) (64639363/5000000000) pt152.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9211759307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3632906461/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1446401977/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-692123271/2500000000) := imul_px (-1446401977/5000000000) (-692123271/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-604137791/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-218366027/2000000000) := imul_px (-604137791/5000000000) (-218366027/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1065745227/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-7134333/250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (105032353/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (673646439/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (588787/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4874821/16777216) := rpow_mid 9 (by norm_num) rp80 rp81 h1 h2
  have hx9r : (15497574250090091873/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (15497574250090091873/512000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5385329/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2637/512) (15247/1048576) (by norm_num) hx9
  have hc9r : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1093246621/2500000000) := cos_encl2 _ (2637/512) (isub (64205893/156250000) (1093246621/2500000000) (imul_nn (4240857631/10000000000) (848261201/2000000000) pt153.1 hd9.1 (by norm_num)) (imul_nx (-131680479/10000000000) (131680479/10000000000) pt153.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4496690771/5000000000) := sin_encl2 _ (2637/512) (iadd (-9117681787/10000000000) (-4496690771/5000000000) (imul_py (-4528005173/5000000000) (-9055052983/10000000000) pt153.2 hd9.1 (by norm_num)) (imul_px (-61671441/10000000000) (61671441/10000000000) pt153.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1093246621/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4496690771/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1153674167/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (635311793/5000000000) := imul_nn (1153674167/10000000000) (635311793/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2649251619/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-252494151/1000000000) := imul_px (-2649251619/10000000000) (-252494151/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (4396447/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (492625133/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-11721397/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (168658137/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1107987/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1148577/4194304) := rpow_mid 10 (by norm_num) rp83 rp84 h1 h2
  have hx10r : (6496283322861461243/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (6496283322861461243/204800000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159437/524288) (175411/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (327/1024) (7987/524288) (by norm_num) hx10
  have hc10r : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9542266019/10000000000) := cos_encl2 _ (327/1024) (isub (2361378571/2500000000) (9542266019/10000000000) (imul_nn (296666853/312500000) (9494441007/10000000000) pt154.1 hd10.1 (by norm_num)) (imul_px (-11956253/2500000000) (11956253/2500000000) pt154.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65679993/200000000) := sin_encl2 _ (327/1024) (iadd (149717943/500000000) (65679993/200000000) (imul_nn (3138997113/10000000000) (3139361397/10000000000) pt154.2 hd10.1 (by norm_num)) (imul_px (-144638253/10000000000) (144638253/10000000000) pt154.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9542266019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (65679993/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (623792829/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2613074131/10000000000) := imul_nn (623792829/2500000000) (2613074131/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (197750967/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (899297349/10000000000) := imul_nn (197750967/2500000000) (899297349/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (80721883/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3598324397/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (383780537/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (871294017/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1048587/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4354485/16777216) := rpow_mid 11 (by norm_num) rp86 rp87 h1 h2
  have hx11r : (33825909665717002721/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (846457031298139839/25600000000000000) := imul_nn (33825909665717002721/1024000000000000000) (846457031298139839/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1695355/1048576) (1728901/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (209/128) (16773/1048576) (by norm_num) hx11
  have hc11r : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92006541/2000000000) := cos_encl2 _ (209/128) (isub (-389708287/5000000000) (-92006541/2000000000) (imul_py (-123952857/2000000000) (-309842497/5000000000) pt155.1 hd11.1 (by norm_num)) (imul_px (-159652289/10000000000) (159652289/10000000000) pt155.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990689871/10000000000) := sin_encl2 _ (209/128) (iadd (4984792749/5000000000) (9990689871/10000000000) (imul_nn (1995899847/2000000000) (4990388067/5000000000) pt155.2 hd11.1 (by norm_num)) (imul_nx (-9913737/10000000000) (9913737/10000000000) pt155.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-92006541/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9990689871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-6321739/312500000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-57504691/5000000000) := imul_px (-6321739/312500000) (-57504691/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (62310563/250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (162066181/625000000) := imul_nn (62310563/250000000) (162066181/625000000) hp11 hs11 (by norm_num)
  have hS11 : (4650009/19531250) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (696663003/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1629991797/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (433564693/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3988577/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4146491/16777216) := rpow_mid 12 (by norm_num) rp89 rp90 h1 h2
  have hx12r : (70106671310442408419/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (877172047375479229/25600000000000000) := imul_nn (70106671310442408419/2048000000000000000) (877172047375479229/25600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (738053/262144) (746747/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (725/256) (4347/262144) (by norm_num) hx12
  have hc12r : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9472846169/10000000000) := cos_encl2 _ (725/256) (isub (-9575189807/10000000000) (-9472846169/10000000000) (imul_py (-238116819/250000000) (-595210201/625000000) pt156.1 hd12.1 (by norm_num)) (imul_px (-50517047/10000000000) (50517047/10000000000) pt156.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3204351953/10000000000) := sin_encl2 _ (725/256) (iadd (1444023769/5000000000) (3204351953/10000000000) (imul_nn (38074879/125000000) (3046409171/10000000000) pt156.2 hd12.1 (by norm_num)) (imul_nx (-78971391/5000000000) (78971391/5000000000) pt156.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9472846169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3204351953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-118325467/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-450410561/2000000000) := imul_px (-118325467/500000000) (-450410561/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (686597823/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (39597799/500000000) := imul_nn (686597823/10000000000) (39597799/500000000) hp12 hs12 (by norm_num)
  have hS12 : (3573817/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (123126221/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3946581417/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (512760291/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (952053/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (990985/4194304) := rpow_mid 13 (by norm_num) rp92 rp93 h1 h2
  have hx13r : (72364916222035879587/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (90542712318423779/2560000000000000) := imul_nn (72364916222035879587/2048000000000000000) (90542712318423779/2560000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2054423/524288) (2072297/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2015/512) (8937/524288) (by norm_num) hx13
  have hc13r : (-1782967343/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1721932669/2500000000) := cos_encl2 _ (2015/512) (isub (-1782967343/2500000000) (-1721932669/2500000000) (imul_py (-7010309263/10000000000) (-1401858157/2000000000) pt157.1 hd13.1 (by norm_num)) (imul_nx (-121560109/10000000000) (121560109/10000000000) pt157.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3625403137/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7010775107/10000000000) := sin_encl2 _ (2015/512) (iadd (-3625403137/5000000000) (-7010775107/10000000000) (imul_py (-7131308719/10000000000) (-3565136331/5000000000) pt157.2 hd13.1 (by norm_num)) (imul_nx (-23899511/2000000000) (23899511/2000000000) pt157.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1782967343/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1721932669/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3625403137/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7010775107/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-67401653/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1563426173/10000000000) := imul_px (-67401653/400000000) (-1563426173/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-214142807/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-795677837/5000000000) := imul_px (-214142807/1250000000) (-795677837/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1670746057/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-332163963/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2233438961/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (884061809/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (912125/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3802097/16777216) := rpow_mid 14 (by norm_num) rp107 rp108 h1 h2
  have hx14r : (930696555505110127/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (116448404669312707/3200000000000000) := imul_nn (930696555505110127/25600000000000000) (116448404669312707/3200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1294835/262144) (1304077/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1269/256) (4621/262144) (by norm_num) hx14
  have hc14r : (2250687961/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (518624191/2000000000) := cos_encl2 _ (1269/256) (isub (2250687961/10000000000) (518624191/2000000000) (imul_nn (2421716299/10000000000) (2422092617/10000000000) pt158.1 hd14.1 (by norm_num)) (imul_nx (-85514169/5000000000) (85514169/5000000000) pt158.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-304529259/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1931607389/2000000000) := sin_encl2 _ (1269/256) (iadd (-304529259/312500000) (-1931607389/2000000000) (imul_py (-9702240327/10000000000) (-4850366453/5000000000) pt158.2 hd14.1 (by norm_num)) (imul_px (-42695961/10000000000) (42695961/10000000000) pt158.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2250687961/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (518624191/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-304529259/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1931607389/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (122362897/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (7345749/125000000) := imul_nn (122362897/2500000000) (7345749/125000000) hp14 hc14 (by norm_num)
  have hi14 : (-2208423199/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1050154799/5000000000) := imul_px (-2208423199/10000000000) (-1050154799/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1181294469/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (255495957/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (12507881/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (717968819/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1752919/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1828685/8388608) := rpow_mid 15 (by norm_num) rp160 rp161 h1 h2
  have hx15r : (76402220323670158723/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3734147347614827/100000000000000) := imul_nn (76402220323670158723/2048000000000000000) (3734147347614827/100000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3087973/524288) (3106715/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12099/2048) (9371/524288) (by norm_num) hx15
  have hc15r : (4618160503/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368896939/10000000000) := cos_encl2 _ (12099/2048) (isub (4618160503/5000000000) (9368896939/10000000000) (imul_nn (9301865933/10000000000) (2325838003/2500000000) pt159.1 hd15.1 (by norm_num)) (imul_nx (-65544927/10000000000) (65544927/10000000000) pt159.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-3833388503/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-218764431/625000000) := sin_encl2 _ (12099/2048) (iadd (-3833388503/10000000000) (-218764431/625000000) (imul_py (-458387823/1250000000) (-733303363/2000000000) pt159.2 hd15.1 (by norm_num)) (imul_px (-166285919/10000000000) (166285919/10000000000) pt159.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (4618160503/5000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9368896939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-3833388503/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-218764431/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (965030347/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2042384303/10000000000) := imul_nn (965030347/5000000000) (2042384303/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-835664279/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-731423049/10000000000) := imul_px (-835664279/10000000000) (-731423049/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (29950649/400000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (114894013/500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-810648517/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (704514589/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-502661307/5000000000) (-315885751/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-11178083067/10000000000) (97145957/100000000) hT hI15 (by norm_num)
  have e3 := icmul (2895091041/1000000000) (6127152909/2000000000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (16767504729/10000000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (20017237247/5000000000) := iadd (16767504729/10000000000) (20017237247/5000000000) (iadd (-12183405681/10000000000) (9398709949/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2578728211/2500000000) (31685614523/10000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-308225133/10000000000) (354658727/10000000000) hM hI15 (by norm_num)
  have f3 := icmul (-2506992837/2000000000) (-2194269147/2000000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (5232899963/2500000000) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (44528803841/10000000000) := isub (5232899963/2500000000) (44528803841/10000000000) (isub (9960254117/10000000000) (3999229957/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (37/64) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-893543133/10000000000) (-162848871/2000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-11523026973/10000000000) (-1259499419/1250000000) hT hi15 (by norm_num)
  have hY := iadd (-6208285053/5000000000) (-10890239707/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (13294141201/5000000000) (7040641201/2500000000) hT hr15 (by norm_num)
  have v2 := imul_nx (154284549/5000000000) (365603123/10000000000) hM hi15 (by norm_num)
  have hYI := isub (26222679279/10000000000) (13926997853/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-259/1024) (-243/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-380782348633/2000000000) (-1900121443271/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2152481079/1250000000) (21545410157/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-194425972927/5000000000) (-91683742787/2500000000) hw hr15 (by norm_num)
  have g2 := imul_px (-360094593/2000000000) (-629749709/5000000000) hwi hi15 (by norm_num)
  have hZ := iadd (-390652418819/10000000000) (-183997235283/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (33235353/100000000) (4400400751/10000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (2779585239/200000000) (79551551707/5000000000) hw hi15 (by norm_num)
  have hZI := isub (-77889784057/5000000000) (-134578861199/10000000000) g3 g4 (by norm_num)
  have hPR2 : (10021166683/5000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (22099172911/5000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6139159953/10000000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (30669803863/10000000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10021166683/5000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6139159953/10000000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (9/16) (37/64) (1765/128) (1828685/8388608) (10021166683/5000000000) (6139159953/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (14093/1024) ≤ t) (h4 : t ≤ (28213/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14093/1024) ≤ t ∧ t ≤ (28213/2048) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp109 rp110 h1 h2
  have hx2r : (4884261607809092151/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9777880702581404821/1024000000000000000) := imul_nn (4884261607809092151/512000000000000000) (9777880702581404821/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1707059/524288) (1712077/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3339/1024) (2509/524288) (by norm_num) hx2
  have hc2r : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4961649359/5000000000) := cos_encl2 _ (3339/1024) (isub (-1986957869/2000000000) (-4961649359/5000000000) (imul_py (-124113761/125000000) (-9928987183/10000000000) pt133.1 hd2.1 (by norm_num)) (imul_nx (-1137693/2000000000) (1137693/2000000000) pt133.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1141148441/10000000000) := sin_encl2 _ (3339/1024) (iadd (-309048557/2500000000) (-1141148441/10000000000) (imul_py (-1188678141/10000000000) (-74291533/625000000) pt133.2 hd2.1 (by norm_num)) (imul_nx (-47516087/10000000000) (47516087/10000000000) pt133.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4961649359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1141148441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6654658679/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-328767897/500000000) := imul_px (-6654658679/10000000000) (-328767897/500000000) hp2 hc2 (by norm_num)
  have hi2 : (-64691/781250) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-9451821/125000000) := imul_px (-64691/781250) (-9451821/125000000) hp2 hs2 (by norm_num)
  have hS2 : (3345341321/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (171232103/500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-64691/781250) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-9451821/125000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp111 rp112 h1 h2
  have hx3r : (7741371492093269777/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30995148500218468787/2048000000000000000) := imul_nn (7741371492093269777/512000000000000000) (30995148500218468787/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2677131/1048576) (2692725/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1311/512) (7797/1048576) (by norm_num) hx3
  have hc3r : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4158922371/5000000000) := cos_encl2 _ (1311/512) (isub (-839970579/1000000000) (-4158922371/5000000000) (imul_py (-835889081/1000000000) (-4179329861/5000000000) pt134.1 hd3.1 (by norm_num)) (imul_px (-2040749/500000000) (2040749/500000000) pt134.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2775569473/5000000000) := sin_encl2 _ (1311/512) (iadd (5426677141/10000000000) (2775569473/5000000000) (imul_nn (548883217/1000000000) (5488983917/10000000000) pt134.2 hd3.1 (by norm_num)) (imul_nx (-62155029/10000000000) (62155029/10000000000) pt134.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4158922371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2775569473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4450701319/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-270769641/625000000) := imul_px (-4450701319/10000000000) (-270769641/625000000) hp3 hc3 (by norm_num)
  have hi3 : (1413230919/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2941348429/10000000000) := imul_nn (1413230919/5000000000) (2941348429/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-552679999/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-226918049/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (999208519/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2185202749/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp113 rp114 h1 h2
  have hx4r : (9768523215624737547/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1955576140515028307/102400000000000000) := imul_nn (9768523215624737547/512000000000000000) (1955576140515028307/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (240741/1048576) (259995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (489/2048) (9627/1048576) (by norm_num) hx4
  have hc4r : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2434502759/2500000000) := cos_encl2 _ (489/2048) (isub (9694173967/10000000000) (2434502759/2500000000) (imul_nn (9715887751/10000000000) (2429074313/2500000000) pt135.1 hd4.1 (by norm_num)) (imul_px (-2714223/1250000000) (2714223/1250000000) pt135.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (613569501/2500000000) := sin_encl2 _ (489/2048) (iadd (2275767233/10000000000) (613569501/2500000000) (imul_nn (2364972779/10000000000) (1182536229/5000000000) pt135.2 hd4.1 (by norm_num)) (imul_px (-44602773/5000000000) (44602773/5000000000) pt135.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2434502759/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (613569501/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (425635207/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2184612837/5000000000) := imul_nn (425635207/1000000000) (2184612837/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (499602473/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (8809433/80000000) := imul_nn (499602473/5000000000) (8809433/80000000) hp4 hs4 (by norm_num)
  have hS4 : (393874009/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1730776739/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (93675687/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1643190937/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp115 rp116 h1 h2
  have hx5r : (22681808499920622531/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4540707182352837287/204800000000000000) := imul_nn (22681808499920622531/1024000000000000000) (4540707182352837287/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3460511/1048576) (3483233/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6781/2048) (11361/1048576) (by norm_num) hx5
  have hc5r : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9837939921/10000000000) := cos_encl2 _ (6781/2048) (isub (-493753009/500000000) (-9837939921/10000000000) (imul_py (-394271573/400000000) (-1232026347/1250000000) pt136.1 hd5.1 (by norm_num)) (imul_nx (-3654171/2000000000) (3654171/2000000000) pt136.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1579434343/10000000000) := sin_encl2 _ (6781/2048) (iadd (-448280979/2500000000) (-1579434343/10000000000) (imul_py (-84316431/500000000) (-1686229639/10000000000) pt136.2 hd5.1 (by norm_num)) (imul_nx (-3337353/312500000) (3337353/312500000) pt136.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9837939921/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1579434343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-778893187/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3783472161/10000000000) := imul_px (-778893187/2000000000) (-3783472161/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-707161261/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-303709207/5000000000) := imul_px (-707161261/10000000000) (-303709207/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-743473863/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-321918683/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2290460723/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (133948173/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp117 rp118 h1 h2
  have hx6r : (25251266199817816253/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10110181981071245057/409600000000000000) := imul_nn (25251266199817816253/1024000000000000000) (10110181981071245057/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3046051/524288) (3058525/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11923/2048) (6237/524288) (by norm_num) hx6
  have hc6r : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9007228159/10000000000) := cos_encl2 _ (11923/2048) (isub (8900669183/10000000000) (9007228159/10000000000) (imul_nn (8953631873/10000000000) (8954265469/10000000000) pt137.1 hd6.1 (by norm_num)) (imul_nx (-5296269/1000000000) (5296269/1000000000) pt137.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4345256593/10000000000) := sin_encl2 _ (11923/2048) (iadd (-2279306947/5000000000) (-4345256593/10000000000) (imul_py (-4452092757/10000000000) (-445177773/1000000000) pt137.2 hd6.1 (by norm_num)) (imul_px (-106521137/10000000000) (106521137/10000000000) pt137.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9007228159/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4345256593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1535908019/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (639370533/2000000000) := imul_nn (1535908019/5000000000) (639370533/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1617946911/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-749821649/5000000000) := imul_px (-1617946911/10000000000) (-749821649/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (93133687/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1437466991/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (168128453/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (589660081/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp119 rp120 h1 h2
  have hx7r : (27423711730623363247/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13724990758830670863/512000000000000000) := imul_nn (27423711730623363247/1024000000000000000) (13724990758830670863/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (54009/32768) (54855/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1701/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-386749263/5000000000) := cos_encl2 _ (1701/1024) (isub (-515349833/5000000000) (-386749263/5000000000) (imul_py (-22553417/250000000) (-112757689/1250000000) pt138.1 hd7.1 (by norm_num)) (imul_px (-64281493/5000000000) (64281493/5000000000) pt138.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9970869963/10000000000) := sin_encl2 _ (1701/1024) (iadd (4973374453/5000000000) (9970869963/10000000000) (imul_nn (9958394531/10000000000) (4979612169/5000000000) pt138.2 hd7.1 (by norm_num)) (imul_nx (-18633/16000000) (18633/16000000) pt138.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-386749263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9970869963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-167313141/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-6090071/250000000) := imul_px (-167313141/5000000000) (-6090071/250000000) hp7 hc7 (by norm_num)
  have hi7 : (1566296643/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3237136137/10000000000) := imul_nn (1566296643/5000000000) (3237136137/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1993715893/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1315665571/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1902553549/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4416456299/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp121 rp122 h1 h2
  have hx8r : (29305569646880751793/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58667284215438350851/2048000000000000000) := imul_nn (29305569646880751793/1024000000000000000) (58667284215438350851/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1827471/524288) (1842033/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7167/2048) (7281/524288) (by norm_num) hx8
  have hc8r : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9316724191/10000000000) := cos_encl2 _ (7167/2048) (isub (-9414929749/10000000000) (-9316724191/10000000000) (imul_py (-4683139283/5000000000) (-4682687687/5000000000) pt139.1 hd8.1 (by norm_num)) (imul_nx (-48651183/10000000000) (48651183/10000000000) pt139.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-843212047/2500000000) := sin_encl2 _ (7167/2048) (iadd (-29066661/80000000) (-843212047/2500000000) (imul_py (-3503259317/10000000000) (-437865187/1250000000) pt139.2 hd8.1 (by norm_num)) (imul_nx (-32518327/2500000000) (32518327/2500000000) pt139.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9316724191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-843212047/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-353694567/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1355262157/5000000000) := imul_px (-353694567/1250000000) (-1355262157/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-545979649/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-981266251/10000000000) := imul_px (-545979649/5000000000) (-981266251/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-835840643/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-19798293/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (13565739/50000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (107349689/312500000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp123 rp124 h1 h2
  have hx9r : (7741371492096539353/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61990297000411912643/2048000000000000000) := imul_nn (7741371492096539353/256000000000000000) (61990297000411912643/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5355065/1048576) (5385671/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10489/2048) (15303/1048576) (by norm_num) hx9
  have hc9r : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2056291757/5000000000) := cos_encl2 _ (10489/2048) (isub (76887507/200000000) (2056291757/5000000000) (imul_nn (3978267579/10000000000) (795738257/2000000000) pt140.1 hd9.1 (by norm_num)) (imul_nx (-133892229/10000000000) (133892229/10000000000) pt140.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9115379467/10000000000) := sin_encl2 _ (10489/2048) (iadd (-9232487149/10000000000) (-9115379467/10000000000) (imul_py (-9174421817/10000000000) (-9173444799/10000000000) pt140.2 hd9.1 (by norm_num)) (imul_px (-14516333/2500000000) (14516333/2500000000) pt140.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2056291757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9115379467/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (521451627/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1154631749/10000000000) := imul_nn (521451627/5000000000) (1154631749/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2592074481/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2472822773/10000000000) := imul_px (-2592074481/10000000000) (-2472822773/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (207062611/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1075438577/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (121073319/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (38494691/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp125 rp126 h1 h2
  have hx10r : (3245033171555189923/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32481416614333092897/1024000000000000000) := imul_nn (3245033171555189923/102400000000000000) (32481416614333092897/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (287149/1048576) (319059/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (37/128) (15955/1048576) (by norm_num) hx10
  have hc10r : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925697753/2000000000) := cos_encl2 _ (37/128) (isub (9540632339/10000000000) (1925697753/2000000000) (imul_nn (4792002879/5000000000) (4792557673/5000000000) pt141.1 hd10.1 (by norm_num)) (imul_px (-43373419/10000000000) (43373419/10000000000) pt141.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (599276673/2000000000) := sin_encl2 _ (37/128) (iadd (2704361571/10000000000) (599276673/2000000000) (imul_nn (712551869/2500000000) (142526873/500000000) pt141.2 hd10.1 (by norm_num)) (imul_px (-29169181/2000000000) (29169181/2000000000) pt141.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925697753/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (599276673/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (9497011/39062500) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2543509583/10000000000) := imul_nn (9497011/39062500) (2543509583/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (689151177/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (158307913/2000000000) := imul_nn (689151177/10000000000) (158307913/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2638297427/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (11309213/31250000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (50639031/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (43847671/250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp127 rp128 h1 h2
  have hx11r : (16896769039767118681/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67651819331485607019/2048000000000000000) := imul_nn (16896769039767118681/512000000000000000) (67651819331485607019/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (12989/8192) (13251/8192) hx11r (by norm_num)
  have hd11 := dtrig _ (205/128) (131/8192) (by norm_num) hx11
  have hc11r : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18467179/1250000000) := cos_encl2 _ (205/128) (isub (-467449631/10000000000) (-18467179/1250000000) (imul_py (-153806599/5000000000) (-61514773/2000000000) pt142.1 hd11.1 (by norm_num)) (imul_px (-159836433/10000000000) (159836433/10000000000) pt142.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000037339/2000000000) := sin_encl2 _ (205/128) (iadd (1248633811/1250000000) (2000037339/2000000000) (imul_nn (2498497399/2500000000) (9995267587/10000000000) pt142.2 hd11.1 (by norm_num)) (imul_nx (-1229777/2500000000) (1229777/2500000000) pt142.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-18467179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000037339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-116863773/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-7115303/2000000000) := imul_px (-116863773/10000000000) (-7115303/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (300682363/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2500075881/10000000000) := imul_nn (300682363/1250000000) (2500075881/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1260716827/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (716674329/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (16078417/50000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4253982721/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp129 rp130 h1 h2
  have hx12r : (35019789415449078859/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70106671310494038209/2048000000000000000) := imul_nn (35019789415449078859/1024000000000000000) (70106671310494038209/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (729489/262144) (738159/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5733/2048) (4335/262144) (by norm_num) hx12
  have hc12r : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4681570359/5000000000) := cos_encl2 _ (5733/2048) (isub (-592214611/625000000) (-4681570359/5000000000) (imul_py (-588745703/625000000) (-4709321623/5000000000) pt143.1 hd12.1 (by norm_num)) (imul_px (-867227/156250000) (867227/156250000) pt143.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3512096389/10000000000) := sin_encl2 _ (5733/2048) (iadd (3200088079/10000000000) (3512096389/10000000000) (imul_nn (419482847/1250000000) (839080423/2500000000) pt143.2 hd12.1 (by norm_num)) (imul_nx (-155774697/10000000000) (155774697/10000000000) pt143.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4681570359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3512096389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2252670801/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1070600553/5000000000) := imul_px (-2252670801/10000000000) (-1070600553/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (365904579/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (417479409/5000000000) := imul_nn (365904579/5000000000) (417479409/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (268762853/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1442170539/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1973746279/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5088941539/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp131 rp132 h1 h2
  have hx13r : (36147831294692221707/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7236491622208753759/204800000000000000) := imul_nn (36147831294692221707/1024000000000000000) (7236491622208753759/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2036451/524288) (2054429/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (3995/1024) (8989/524288) (by norm_num) hx13
  have hc13r : (-921000231/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7130758987/10000000000) := cos_encl2 _ (3995/1024) (isub (-921000231/1250000000) (-7130758987/10000000000) (imul_py (-906239151/1250000000) (-7248847627/10000000000) pt144.1 hd13.1 (by norm_num)) (imul_nx (-369027/31250000) (369027/31250000) pt144.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7011880917/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6762266791/10000000000) := sin_encl2 _ (3995/1024) (iadd (-7011880917/10000000000) (-6762266791/10000000000) (imul_py (-6887580017/10000000000) (-6886567691/10000000000) pt144.2 hd13.1 (by norm_num)) (imul_nx (-1243009/100000000) (1243009/100000000) pt144.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-921000231/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7130758987/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7011880917/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6762266791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-836221871/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-777502201/5000000000) := imul_px (-836221871/5000000000) (-777502201/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-159160877/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-36866183/250000000) := imul_px (-159160877/1000000000) (-36866183/250000000) hp13 hs13 (by norm_num)
  have hS13 : (-1403680889/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-112833863/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (588970947/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3614294219/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (11459689/2500000000) (148044469/2500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (6484662153/2000000000) (49790079493/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-10870884323/5000000000) (-10107528613/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (85819047/80000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (30167200143/10000000000) := iadd (85819047/80000000) (30167200143/10000000000) (iadd (32469149521/10000000000) (50382257369/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-386738759/200000000) (-1552898077/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-762390187/5000000000) (-239269447/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (-2069091401/1000000000) (-479260379/250000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (395277499/5000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (20662796307/10000000000) := isub (395277499/5000000000) (20662796307/10000000000) (isub (-9189930081/5000000000) (-28117703/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (315860269/5000000000) (176390551/2500000000) hM hr13 (by norm_num)
  have u2 := imul_px (-10962904841/5000000000) (-10147560879/5000000000) hT hi13 (by norm_num)
  have hY := iadd (-2661761143/1250000000) (-9794779777/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5759845617/2500000000) (-10700525897/5000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (599075473/10000000000) (13429199/200000000) hM hi13 (by norm_num)
  have hYI := isub (-11855421209/5000000000) (-22000127267/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-190025327921/1000000000) (-1896466455459/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (860168457/400000000) (516595459/200000000) hT h2s (by norm_num)
  have g1 := imul_nx (36862671081/1250000000) (317806670503/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-1027772329/2500000000) (-1585556387/5000000000) hwi hi13 (by norm_num)
  have hZ := iadd (72697569833/2500000000) (314635557729/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4319884213/10000000000) (-1671957171/5000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (279661917601/10000000000) (151222989221/5000000000) hw hi13 (by norm_num)
  have hZI := isub (-61353172531/2000000000) (-283005831943/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2798275113/1250000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (10707784829/2500000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9824170793/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (119937803/39062500) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2798275113/1250000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9824170793/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (37/64) (19/32) (28213/2048) (3808217/16777216) (2798275113/1250000000) (9824170793/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (37/64) ≤ σ) (h2 : σ ≤ (19/32)) (h3 : (28213/2048) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28213/2048) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-27/64) ≤ σ - 1 ∧ σ - 1 ≤ (-13/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (1389611/2097152) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2809487/4194304) := rpow_mid 2 (by norm_num) rp109 rp110 h1 h2
  have hx2r : (9777880702555730991/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (9777880702555730991/1024000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (427999/131072) (429217/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6697/2048) (609/131072) (by norm_num) hx2
  have hc2r : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911588207/10000000000) := cos_encl2 _ (6697/2048) (isub (-4961798341/5000000000) (-9911588207/10000000000) (imul_py (-9917645971/10000000000) (-4958769459/5000000000) pt146.1 hd2.1 (by norm_num)) (imul_nx (-5950711/10000000000) (5950711/10000000000) pt146.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1234647149/10000000000) := sin_encl2 _ (6697/2048) (iadd (-1326821719/10000000000) (-1234647149/10000000000) (imul_py (-1280741347/10000000000) (-1280727521/10000000000) pt146.2 hd2.1 (by norm_num)) (imul_nx (-11520093/2500000000) (11520093/2500000000) pt146.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9911588207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1234647149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3323580727/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3283799171/5000000000) := imul_px (-3323580727/5000000000) (-3283799171/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-177750033/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-409049811/5000000000) := imul_px (-177750033/2000000000) (-409049811/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1676419273/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1716200829/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-177750033/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-409049811/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4369171/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4444821/8388608) := rpow_mid 3 (by norm_num) rp111 rp112 h1 h2
  have hx3r : (15497574250083546457/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (15497574250083546457/1024000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (336583/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2637/1024) (953/131072) (by norm_num) hx3
  have hc3r : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4199579137/5000000000) := cos_encl2 _ (2637/1024) (isub (-847741103/1000000000) (-4199579137/5000000000) (imul_py (-527399761/625000000) (-1054771641/1250000000) pt147.1 hd3.1 (by norm_num)) (imul_px (-19507427/5000000000) (19507427/5000000000) pt147.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2713654357/5000000000) := sin_encl2 _ (2637/1024) (iadd (1326114719/2500000000) (2713654357/5000000000) (imul_nn (5365812877/10000000000) (5365954713/10000000000) pt147.2 hd3.1 (by norm_num)) (imul_nx (-61354001/10000000000) (61354001/10000000000) pt147.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4199579137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2713654357/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-179674981/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-874933213/2000000000) := imul_px (-179674981/400000000) (-874933213/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (690701243/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2875735253/10000000000) := imul_nn (690701243/2500000000) (2875735253/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1139035979/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-942264407/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1874054807/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2057635631/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7366253/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3763779/8388608) := rpow_mid 4 (by norm_num) rp113 rp114 h1 h2
  have hx4r : (19555761405124581027/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (19555761405124581027/1024000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (64887/262144) (69769/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (263/1024) (2441/262144) (by norm_num) hx4
  have hc4r : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (605977453/625000000) := cos_encl2 _ (263/1024) (isub (9647912603/10000000000) (605977453/625000000) (imul_nn (9671566267/10000000000) (604499099/625000000) pt148.1 hd4.1 (by norm_num)) (imul_px (-739177/312500000) (739177/312500000) pt148.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (657569479/2500000000) := sin_encl2 _ (263/1024) (iadd (2450042993/10000000000) (657569479/2500000000) (imul_nn (254010539/1000000000) (2540215519/10000000000) pt148.2 hd4.1 (by norm_num)) (imul_px (-90062397/10000000000) (90062397/10000000000) pt148.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (605977453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (657569479/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2118020211/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (435021441/1000000000) := imul_nn (2118020211/5000000000) (435021441/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (215144593/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1180146311/10000000000) := imul_nn (215144593/2000000000) (1180146311/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3097004443/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3407950003/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (737444443/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1618890971/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6452177/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (413531/1048576) := rpow_mid 5 (by norm_num) rp115 rp116 h1 h2
  have hx5r : (45407071823476940571/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (45407071823476940571/2048000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1741613/524288) (1752787/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6825/2048) (5587/524288) (by norm_num) hx5
  have hc5r : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898753853/5000000000) := cos_encl2 _ (6825/2048) (isub (-4919255053/5000000000) (-4898753853/5000000000) (imul_py (-9818287643/10000000000) (-9817730169/10000000000) pt149.1 hd5.1 (by norm_num)) (imul_nx (-20222463/10000000000) (20222463/10000000000) pt149.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1792955189/10000000000) := sin_encl2 _ (6825/2048) (iadd (-2002317293/10000000000) (-1792955189/10000000000) (imul_py (-474422529/2500000000) (-948791183/5000000000) pt149.2 hd5.1 (by norm_num)) (imul_nx (-104627177/10000000000) (104627177/10000000000) pt149.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4898753853/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1792955189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-194002577/500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3767922751/10000000000) := imul_px (-194002577/500000000) (-3767922751/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-197415417/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-689534201/10000000000) := imul_px (-197415417/2500000000) (-689534201/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-783047097/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-89993187/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (270014513/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2548247741/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5790185/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5954583/16777216) := rpow_mid 6 (by norm_num) rp117 rp118 h1 h2
  have hx6r : (50550909905304764773/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (50550909905304764773/2048000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (382291/65536) (383853/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (11971/2048) (781/65536) (by norm_num) hx6
  have hc6r : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1821336671/2000000000) := cos_encl2 _ (11971/2048) (isub (225123969/250000000) (1821336671/2000000000) (imul_nn (2263874881/2500000000) (9056142591/10000000000) pt150.1 hd6.1 (by norm_num)) (imul_nx (-12635191/2500000000) (12635191/2500000000) pt150.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1033199847/2500000000) := sin_encl2 _ (11971/2048) (iadd (-543618339/1250000000) (-1033199847/2500000000) (imul_py (-2120511813/5000000000) (-2120361237/5000000000) pt150.2 hd6.1 (by norm_num)) (imul_px (-53961543/5000000000) (53961543/5000000000) pt150.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1821336671/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1033199847/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3107808657/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3232151383/10000000000) := imul_nn (3107808657/10000000000) (3232151383/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-771765833/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-71315983/500000000) := imul_px (-771765833/5000000000) (-71315983/500000000) hp6 hs6 (by norm_num)
  have hS6 : (58119039/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (574435727/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (308292219/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1121928081/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1320939/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (170215/524288) := rpow_mid 7 (by norm_num) rp119 rp120 h1 h2
  have hx7r : (54899963035271194727/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (54899963035271194727/2048000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (877399/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1727/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1025286017/10000000000) := cos_encl2 _ (1727/1024) (isub (-256799093/2000000000) (-1025286017/10000000000) (imul_py (-57734483/500000000) (-577295911/5000000000) pt151.1 hd7.1 (by norm_num)) (imul_px (-25861161/2000000000) (25861161/2000000000) pt151.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9948142233/10000000000) := sin_encl2 _ (1727/1024) (iadd (99172379/100000000) (9948142233/10000000000) (imul_nn (9932269251/10000000000) (4966555441/5000000000) pt151.2 hd7.1 (by norm_num)) (imul_nx (-15031351/10000000000) (15031351/10000000000) pt151.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1025286017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9948142233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-41686113/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-161449943/5000000000) := imul_px (-41686113/1000000000) (-161449943/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (780824799/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3229757367/10000000000) := imul_nn (780824799/2500000000) (3229757367/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (190790043/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2549278749/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1869941817/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (543960681/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4881013/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5042213/16777216) := rpow_mid 8 (by norm_num) rp121 rp122 h1 h2
  have hx8r : (58667284215386833913/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (58667284215386833913/2048000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3684057/1048576) (3713319/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (903/256) (14631/1048576) (by norm_num) hx8
  have hc8r : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9211759307/10000000000) := cos_encl2 _ (903/256) (isub (-9317660569/10000000000) (-9211759307/10000000000) (imul_py (-4632580451/5000000000) (-4632129487/5000000000) pt152.1 hd8.1 (by norm_num)) (imul_nx (-52499667/10000000000) (52499667/10000000000) pt152.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3632906461/10000000000) := sin_encl2 _ (903/256) (iadd (-486478773/1250000000) (-3632906461/10000000000) (imul_py (-1881275729/5000000000) (-3762185187/10000000000) pt152.2 hd8.1 (by norm_num)) (imul_nx (-64639363/5000000000) (64639363/5000000000) pt152.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9211759307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3632906461/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2800323323/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-267998677/1000000000) := imul_px (-2800323323/10000000000) (-267998677/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1169647977/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-264231319/2500000000) := imul_px (-1169647977/10000000000) (-264231319/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-892422893/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-130708021/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2570235657/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (823690043/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (142229/524288) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4710301/16777216) := rpow_mid 9 (by norm_num) rp123 rp124 h1 h2
  have hx9r : (15497574250090091873/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (15497574250090091873/512000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5385329/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2637/512) (15247/1048576) (by norm_num) hx9
  have hc9r : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1093246621/2500000000) := cos_encl2 _ (2637/512) (isub (64205893/156250000) (1093246621/2500000000) (imul_nn (4240857631/10000000000) (848261201/2000000000) pt153.1 hd9.1 (by norm_num)) (imul_nx (-131680479/10000000000) (131680479/10000000000) pt153.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4496690771/5000000000) := sin_encl2 _ (2637/512) (iadd (-9117681787/10000000000) (-4496690771/5000000000) (imul_py (-4528005173/5000000000) (-9055052983/10000000000) pt153.2 hd9.1 (by norm_num)) (imul_px (-61671441/10000000000) (61671441/10000000000) pt153.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1093246621/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4496690771/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (278684691/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1227741397/10000000000) := imul_nn (278684691/2500000000) (1227741397/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-79995069/312500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2439727141/10000000000) := imul_px (-79995069/312500000) (-2439727141/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (222315871/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (34282293/312500000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (10393449/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (855033031/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2137665/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4431953/16777216) := rpow_mid 10 (by norm_num) rp125 rp126 h1 h2
  have hx10r : (6496283322861461243/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (6496283322861461243/204800000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159437/524288) (175411/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (327/1024) (7987/524288) (by norm_num) hx10
  have hc10r : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9542266019/10000000000) := cos_encl2 _ (327/1024) (isub (2361378571/2500000000) (9542266019/10000000000) (imul_nn (296666853/312500000) (9494441007/10000000000) pt154.1 hd10.1 (by norm_num)) (imul_px (-11956253/2500000000) (11956253/2500000000) pt154.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65679993/200000000) := sin_encl2 _ (327/1024) (iadd (149717943/500000000) (65679993/200000000) (imul_nn (3138997113/10000000000) (3139361397/10000000000) pt154.2 hd10.1 (by norm_num)) (imul_px (-144638253/10000000000) (144638253/10000000000) pt154.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9542266019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (65679993/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2406995927/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2520732553/10000000000) := imul_nn (2406995927/10000000000) (2520732553/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (95381381/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (216879429/2500000000) := imul_nn (95381381/1250000000) (216879429/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (1314655899/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3617765929/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (773444497/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1722550747/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2020053/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4194353/16777216) := rpow_mid 11 (by norm_num) rp127 rp128 h1 h2
  have hx11r : (33825909665717002721/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (846457031298139839/25600000000000000) := imul_nn (33825909665717002721/1024000000000000000) (846457031298139839/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1695355/1048576) (1728901/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (209/128) (16773/1048576) (by norm_num) hx11
  have hc11r : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92006541/2000000000) := cos_encl2 _ (209/128) (isub (-389708287/5000000000) (-92006541/2000000000) (imul_py (-123952857/2000000000) (-309842497/5000000000) pt155.1 hd11.1 (by norm_num)) (imul_px (-159652289/10000000000) (159652289/10000000000) pt155.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990689871/10000000000) := sin_encl2 _ (209/128) (iadd (4984792749/5000000000) (9990689871/10000000000) (imul_nn (1995899847/2000000000) (4990388067/5000000000) pt155.2 hd11.1 (by norm_num)) (imul_nx (-9913737/10000000000) (9913737/10000000000) pt155.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-92006541/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9990689871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-9742821/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-110780053/10000000000) := imul_px (-9742821/500000000) (-110780053/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2400766741/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2497701647/10000000000) := imul_nn (2400766741/10000000000) (2497701647/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1217227689/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (876746469/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1587105619/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2110126197/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1918341/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1994291/8388608) := rpow_mid 12 (by norm_num) rp129 rp130 h1 h2
  have hx12r : (70106671310442408419/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (877172047375479229/25600000000000000) := imul_nn (70106671310442408419/2048000000000000000) (877172047375479229/25600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (738053/262144) (746747/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (725/256) (4347/262144) (by norm_num) hx12
  have hc12r : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9472846169/10000000000) := cos_encl2 _ (725/256) (isub (-9575189807/10000000000) (-9472846169/10000000000) (imul_py (-238116819/250000000) (-595210201/625000000) pt156.1 hd12.1 (by norm_num)) (imul_px (-50517047/10000000000) (50517047/10000000000) pt156.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3204351953/10000000000) := sin_encl2 _ (725/256) (iadd (1444023769/5000000000) (3204351953/10000000000) (imul_nn (38074879/125000000) (3046409171/10000000000) pt156.2 hd12.1 (by norm_num)) (imul_nx (-78971391/5000000000) (78971391/5000000000) pt156.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9472846169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3204351953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1138193301/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1083144497/5000000000) := imul_px (-1138193301/5000000000) (-1083144497/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (330225229/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (190449067/2500000000) := imul_nn (330225229/5000000000) (190449067/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (19758597/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (670348441/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (59916589/156250000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2491024331/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3658607/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3808217/16777216) := rpow_mid 13 (by norm_num) rp131 rp132 h1 h2
  have hx13r : (72364916222035879587/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (90542712318423779/2560000000000000) := imul_nn (72364916222035879587/2048000000000000000) (90542712318423779/2560000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2054423/524288) (2072297/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2015/512) (8937/524288) (by norm_num) hx13
  have hc13r : (-1782967343/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1721932669/2500000000) := cos_encl2 _ (2015/512) (isub (-1782967343/2500000000) (-1721932669/2500000000) (imul_py (-7010309263/10000000000) (-1401858157/2000000000) pt157.1 hd13.1 (by norm_num)) (imul_nx (-121560109/10000000000) (121560109/10000000000) pt157.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3625403137/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7010775107/10000000000) := sin_encl2 _ (2015/512) (iadd (-3625403137/5000000000) (-7010775107/10000000000) (imul_py (-7131308719/10000000000) (-3565136331/5000000000) pt157.2 hd13.1 (by norm_num)) (imul_nx (-23899511/2000000000) (23899511/2000000000) pt157.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1782967343/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1721932669/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3625403137/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7010775107/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-10117779/62500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-751003613/5000000000) := imul_px (-10117779/62500000) (-751003613/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1645841821/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1528839521/10000000000) := imul_px (-1645841821/10000000000) (-1528839521/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-182596983/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-20163793/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (17510559/80000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3453209141/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (437639/2097152) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3648505/16777216) := rpow_mid 14 (by norm_num) rp162 rp163 h1 h2
  have hx14r : (930696555505110127/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (116448404669312707/3200000000000000) := imul_nn (930696555505110127/25600000000000000) (116448404669312707/3200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1294835/262144) (1304077/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (1269/256) (4621/262144) (by norm_num) hx14
  have hc14r : (2250687961/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (518624191/2000000000) := cos_encl2 _ (1269/256) (isub (2250687961/10000000000) (518624191/2000000000) (imul_nn (2421716299/10000000000) (2422092617/10000000000) pt158.1 hd14.1 (by norm_num)) (imul_nx (-85514169/5000000000) (85514169/5000000000) pt158.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-304529259/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1931607389/2000000000) := sin_encl2 _ (1269/256) (iadd (-304529259/312500000) (-1931607389/2000000000) (imul_py (-9702240327/10000000000) (-4850366453/5000000000) pt158.2 hd14.1 (by norm_num)) (imul_px (-42695961/10000000000) (42695961/10000000000) pt158.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2250687961/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (518624191/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-304529259/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1931607389/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (469679273/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (22556817/400000000) := imul_nn (469679273/10000000000) (22556817/400000000) hp14 hc14 (by norm_num)
  have hi14 : (-211921029/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-503865913/2500000000) := imul_px (-211921029/1000000000) (-503865913/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-991096591/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (402610081/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (13921917/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1437745489/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-21231391/1250000000) (3344951/80000000) hM hS14 (by norm_num)
  have e2 := imul_nn (958933213/10000000000) (19825162407/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (3287754911/5000000000) (157897719/200000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (7364591907/10000000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (439658863/156250000) := iadd (7364591907/10000000000) (439658863/156250000) (iadd (157816417/2000000000) (10121640641/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13666292837/10000000000) (5551615571/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-606548879/10000000000) (-28278893/10000000000) hM hI14 (by norm_num)
  have f3 := icmul (-1483447203/500000000) (-3527061391/1250000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (113894353/78125000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (3582710851/1000000000) := isub (113894353/78125000) (3582710851/1000000000) (isub (-1704751743/1250000000) (123163289/200000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (37/64) ≤ σ ∧ σ ≤ (19/32) := ⟨h1, h2⟩
  have h2s : (5/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-23790393/1000000000) (-47701801/2500000000) hM hr14 (by norm_num)
  have u2 := imul_px (-1461096157/500000000) (-27764783209/10000000000) hT hi14 (by norm_num)
  have hY := iadd (-2945982707/1000000000) (-27955590413/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6470244789/10000000000) (3887966993/5000000000) hT hr14 (by norm_num)
  have v2 := imul_nx (204695527/2500000000) (447020921/5000000000) hM hi14 (by norm_num)
  have hYI := isub (5576202947/10000000000) (3478575939/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-587158203/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1903887329103/10000000000) (-237512128651/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (21524810791/10000000000) (6463623047/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-53682047589/5000000000) (-8924361913/1000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-5479110589/10000000000) (-271140461/625000000) hwi hi14 (by norm_num)
  have hZ := iadd (-112843205767/10000000000) (-46790933253/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (252743937/2500000000) (1457987623/10000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (95739412441/2500000000) (100868440471/2500000000) hw hi14 (by norm_num)
  have hZI := isub (-50307848267/1250000000) (-381499662141/10000000000) g3 g4 (by norm_num)
  have hPR2 : (5167675341/2500000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (5288880731/1250000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4352144711/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (6153635143/2000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5167675341/2500000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4352144711/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (37/64) (19/32) (1765/128) (3648505/16777216) (5167675341/2500000000) (4352144711/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

end RB2_H_c18
end EM

#print axioms EM.RB2_H_c18.tile0
#print axioms EM.RB2_H_c18.tile1
#print axioms EM.RB2_H_c18.tile2
#print axioms EM.RB2_H_c18.tile3
#print axioms EM.RB2_H_c18.tile4
#print axioms EM.RB2_H_c18.tile5
#print axioms EM.RB2_H_c18.tile6
#print axioms EM.RB2_H_c18.tile7
#print axioms EM.RB2_H_c18.tile8
#print axioms EM.RB2_H_c18.tile9
