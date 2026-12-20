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
namespace RB2_H_c19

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

theorem pt0 : ((-9944423873/10000000000) ≤ Real.cos (3325/1024) ∧ Real.cos (3325/1024) ≤ (-155381623/156250000)) ∧ ((-1052821851/10000000000) ≤ Real.sin (3325/1024) ∧ Real.sin (3325/1024) ≤ (-21056437/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (39/64) 39 64 (10997137/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (11116893/16777216) :=
  rpow_hi 2 (by norm_num) (19/32) 38 64 (11116893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-329561737/400000000) ≤ Real.cos (325/128) ∧ Real.cos (325/128) ≤ (-257470107/312500000)) ∧ ((5667288897/10000000000) ≤ Real.sin (325/128) ∧ Real.sin (325/128) ≤ (2833644449/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (39/64) 39 64 (8589621/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (8738347/16777216) :=
  rpow_hi 3 (by norm_num) (19/32) 38 64 (8738347/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((391093081/400000000) ≤ Real.cos (433/2048) ∧ Real.cos (433/2048) ≤ (4888663513/5000000000)) ∧ ((131158841/625000000) ≤ Real.sin (433/2048) ∧ Real.sin (433/2048) ≤ (2098541457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (39/64) 39 64 (7208409/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3683129/8388608) :=
  rpow_hi 4 (by norm_num) (19/32) 38 64 (3683129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-4952668733/5000000000) ≤ Real.cos (1679/512) ∧ Real.cos (1679/512) ≤ (-1981067493/2000000000)) ∧ ((-1372694323/10000000000) ≤ Real.sin (1679/512) ∧ Real.sin (1679/512) ≤ (-686347161/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (39/64) 39 64 (786493/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3226091/8388608) :=
  rpow_hi 5 (by norm_num) (19/32) 38 64 (3226091/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((878991857/1000000000) ≤ Real.cos (5925/1024) ∧ Real.cos (5925/1024) ≤ (8789918571/10000000000)) ∧ ((-2384183903/5000000000) ≤ Real.sin (5925/1024) ∧ Real.sin (5925/1024) ≤ (-953673561/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (39/64) 39 64 (5630329/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2895095/8388608) :=
  rpow_hi 6 (by norm_num) (19/32) 38 64 (2895095/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-258695777/5000000000) ≤ Real.cos (3323/2048) ∧ Real.cos (3323/2048) ≤ (-517391553/10000000000)) ∧ ((9986606329/10000000000) ≤ Real.sin (3323/2048) ∧ Real.sin (3323/2048) ≤ (998660633/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (39/64) 39 64 (2562761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (5283761/16777216) :=
  rpow_hi 7 (by norm_num) (19/32) 38 64 (5283761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4751024699/5000000000) ≤ Real.cos (7083/2048) ∧ Real.cos (7083/2048) ≤ (-9502049397/10000000000)) ∧ ((-311625693/1000000000) ≤ Real.sin (7083/2048) ∧ Real.sin (7083/2048) ≤ (-3116256929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (39/64) 39 64 (1181243/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (2440509/8388608) :=
  rpow_hi 8 (by norm_num) (19/32) 38 64 (2440509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((3576367311/10000000000) ≤ Real.cos (325/64) ∧ Real.cos (325/64) ≤ (223522957/625000000)) ∧ ((-1867721573/2000000000) ≤ Real.sin (325/64) ∧ Real.sin (325/64) ≤ (-1167325983/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (39/64) 39 64 (2198863/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4551333/16777216) :=
  rpow_hi 9 (by norm_num) (19/32) 38 64 (4551333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((606539579/625000000) ≤ Real.cos (499/2048) ∧ Real.cos (499/2048) ≤ (1940926653/2000000000)) ∧ ((603121733/2500000000) ≤ Real.sin (499/2048) ∧ Real.sin (499/2048) ≤ (2412486933/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (39/64) 39 64 (4124247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4275335/16777216) :=
  rpow_hi 10 (by norm_num) (19/32) 38 64 (4275335/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((8298173/500000000) ≤ Real.cos (3183/2048) ∧ Real.cos (3183/2048) ≤ (165963461/10000000000)) ∧ ((9998622711/10000000000) ≤ Real.sin (3183/2048) ∧ Real.sin (3183/2048) ≤ (1249827839/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (39/64) 39 64 (3891535/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (4040111/16777216) :=
  rpow_hi 11 (by norm_num) (19/32) 38 64 (4040111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-1155610783/1250000000) ≤ Real.cos (5633/2048) ∧ Real.cos (5633/2048) ≤ (-9244886263/10000000000)) ∧ ((381209627/1000000000) ≤ Real.sin (5633/2048) ∧ Real.sin (5633/2048) ≤ (3812096271/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (39/64) 39 64 (3690571/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3836687/16777216) :=
  rpow_hi 12 (by norm_num) (19/32) 38 64 (3836687/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-3793498537/5000000000) ≤ Real.cos (7887/2048) ∧ Real.cos (7887/2048) ≤ (-7586997073/10000000000)) ∧ ((-6514405223/10000000000) ≤ Real.sin (7887/2048) ∧ Real.sin (7887/2048) ≤ (-3257202611/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (39/64) 39 64 (3514879/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (914653/4194304) :=
  rpow_hi 13 (by norm_num) (19/32) 38 64 (914653/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1565927827/10000000000) ≤ Real.cos (9973/2048) ∧ Real.cos (9973/2048) ≤ (391481957/2500000000)) ∧ ((-4938316263/5000000000) ≤ Real.sin (9973/2048) ∧ Real.sin (9973/2048) ≤ (-395065301/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (39/64) 39 64 (3359679/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3501117/16777216) :=
  rpow_hi 14 (by norm_num) (19/32) 38 64 (3501117/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((111737451/125000000) ≤ Real.cos (2979/512) ∧ Real.cos (2979/512) ≤ (8938996081/10000000000)) ∧ ((-4482672091/10000000000) ≤ Real.sin (2979/512) ∧ Real.sin (2979/512) ≤ (-448267209/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (39/64) 39 64 (1610679/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (1680297/8388608) :=
  rpow_hi 15 (by norm_num) (19/32) 38 64 (1680297/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((9119224751/10000000000) ≤ Real.cos (433/1024) ∧ Real.cos (433/1024) ≤ (569951547/625000000)) ∧ ((2051812609/5000000000) ≤ Real.sin (433/1024) ∧ Real.sin (433/1024) ≤ (4103625219/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (39/64) 39 64 (1548563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (3234253/16777216) :=
  rpow_hi 16 (by norm_num) (19/32) 38 64 (3234253/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((3092922221/10000000000) ≤ Real.cos (2573/2048) ∧ Real.cos (2573/2048) ≤ (1546461111/5000000000)) ∧ ((9509670453/10000000000) ≤ Real.sin (2573/2048) ∧ Real.sin (2573/2048) ≤ (4754835227/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-((39/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (39/64) 39 64 (746199/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((19/32):ℝ)) ≤ (97497/524288) :=
  rpow_hi 17 (by norm_num) (19/32) 38 64 (97497/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 40 64 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp49 : (((2:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5498571/8388608) :=
  rpow_hi 2 (by norm_num) (39/64) 39 64 (5498571/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 40 64 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((3:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4294813/8388608) :=
  rpow_hi 3 (by norm_num) (39/64) 39 64 (4294813/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp52 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 40 64 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((4:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (3604207/8388608) :=
  rpow_hi 4 (by norm_num) (39/64) 39 64 (3604207/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 40 64 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((5:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (6291949/16777216) :=
  rpow_hi 5 (by norm_num) (39/64) 39 64 (6291949/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 40 64 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((6:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (2815167/8388608) :=
  rpow_hi 6 (by norm_num) (39/64) 39 64 (2815167/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 40 64 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((7:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (5125527/16777216) :=
  rpow_hi 7 (by norm_num) (39/64) 39 64 (5125527/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 8 (by norm_num) (5/8) 40 64 (2286959/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((8:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4724977/16777216) :=
  rpow_hi 8 (by norm_num) (39/64) 39 64 (4724977/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 9 (by norm_num) (5/8) 40 64 (4249307/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((9:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (4397731/16777216) :=
  rpow_hi 9 (by norm_num) (39/64) 39 64 (4397731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 10 (by norm_num) (5/8) 40 64 (1989251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((10:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (1031063/4194304) :=
  rpow_hi 10 (by norm_num) (39/64) 39 64 (1031063/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 11 (by norm_num) (5/8) 40 64 (937107/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((11:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (972885/4194304) :=
  rpow_hi 11 (by norm_num) (39/64) 39 64 (972885/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 12 (by norm_num) (5/8) 40 64 (443753/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((12:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (230661/1048576) :=
  rpow_hi 12 (by norm_num) (39/64) 39 64 (230661/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 13 (by norm_num) (5/8) 40 64 (3376797/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((13:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (878721/4194304) :=
  rpow_hi 13 (by norm_num) (39/64) 39 64 (878721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 14 (by norm_num) (5/8) 40 64 (3223959/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((14:ℕ)):ℝ)^(-((39/64):ℝ)) ≤ (839921/4194304) :=
  rpow_hi 14 (by norm_num) (39/64) 39 64 (839921/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((-124113761/125000000) ≤ Real.cos (3339/1024) ∧ Real.cos (3339/1024) ≤ (-9929100879/10000000000)) ∧ ((-1188678141/10000000000) ≤ Real.sin (3339/1024) ∧ Real.sin (3339/1024) ≤ (-59433907/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-835889081/1000000000) ≤ Real.cos (1311/512) ∧ Real.cos (1311/512) ≤ (-8358890809/10000000000)) ∧ ((1372245979/2500000000) ≤ Real.sin (1311/512) ∧ Real.sin (1311/512) ≤ (5488983917/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((9716297251/10000000000) ≤ Real.cos (489/2048) ∧ Real.cos (489/2048) ≤ (2429074313/2500000000)) ∧ ((2365072457/10000000000) ≤ Real.sin (489/2048) ∧ Real.sin (489/2048) ≤ (1182536229/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-394271573/400000000) ≤ Real.cos (6781/2048) ∧ Real.cos (6781/2048) ≤ (-2464197331/2500000000)) ∧ ((-84316431/500000000) ≤ Real.sin (6781/2048) ∧ Real.sin (6781/2048) ≤ (-1686328619/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((2238566367/2500000000) ≤ Real.cos (11923/2048) ∧ Real.cos (11923/2048) ≤ (8954265469/10000000000)) ∧ ((-4452092757/10000000000) ≤ Real.sin (11923/2048) ∧ Real.sin (11923/2048) ≤ (-1113023189/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-22553417/250000000) ≤ Real.cos (1701/1024) ∧ Real.cos (1701/1024) ≤ (-902136679/10000000000)) ∧ ((9959224337/10000000000) ≤ Real.sin (1701/1024) ∧ Real.sin (1701/1024) ≤ (4979612169/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((-4683139283/5000000000) ≤ Real.cos (7167/2048) ∧ Real.cos (7167/2048) ≤ (-1873255713/2000000000)) ∧ ((-3503259317/10000000000) ≤ Real.sin (7167/2048) ∧ Real.sin (7167/2048) ≤ (-875814829/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((994672821/2500000000) ≤ Real.cos (10489/2048) ∧ Real.cos (10489/2048) ≤ (795738257/2000000000)) ∧ ((-9174421817/10000000000) ≤ Real.sin (10489/2048) ∧ Real.sin (10489/2048) ≤ (-1146802727/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((1917023069/2000000000) ≤ Real.cos (37/128) ∧ Real.cos (37/128) ≤ (4792557673/5000000000)) ∧ ((2850537459/10000000000) ≤ Real.sin (37/128) ∧ Real.sin (37/128) ≤ (142526873/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-153806599/5000000000) ≤ Real.cos (205/128) ∧ Real.cos (205/128) ≤ (-307613197/10000000000)) ∧ ((4997633793/5000000000) ≤ Real.sin (205/128) ∧ Real.sin (205/128) ≤ (9995267587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-588745703/625000000) ≤ Real.cos (5733/2048) ∧ Real.cos (5733/2048) ≤ (-9419931247/10000000000)) ∧ ((3356321691/10000000000) ≤ Real.sin (5733/2048) ∧ Real.sin (5733/2048) ≤ (839080423/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((-906239151/1250000000) ≤ Real.cos (3995/1024) ∧ Real.cos (3995/1024) ≤ (-7249913207/10000000000)) ∧ ((-6887580017/10000000000) ≤ Real.sin (3995/1024) ∧ Real.sin (3995/1024) ≤ (-430473751/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((-9917645971/10000000000) ≤ Real.cos (6697/2048) ∧ Real.cos (6697/2048) ≤ (-991764597/1000000000)) ∧ ((-1280741347/10000000000) ≤ Real.sin (6697/2048) ∧ Real.sin (6697/2048) ≤ (-640370673/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-527399761/625000000) ≤ Real.cos (2637/1024) ∧ Real.cos (2637/1024) ≤ (-337535847/400000000)) ∧ ((670744339/1250000000) ≤ Real.sin (2637/1024) ∧ Real.sin (2637/1024) ≤ (5365954713/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((9671985583/10000000000) ≤ Real.cos (263/1024) ∧ Real.cos (263/1024) ≤ (604499099/625000000)) ∧ ((1270107759/5000000000) ≤ Real.sin (263/1024) ∧ Real.sin (263/1024) ≤ (2540215519/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt89 : ((-9818287643/10000000000) ≤ Real.cos (6825/2048) ∧ Real.cos (6825/2048) ≤ (-4909143821/5000000000)) ∧ ((-474422529/2500000000) ≤ Real.sin (6825/2048) ∧ Real.sin (6825/2048) ≤ (-379538023/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt90 : ((905614259/1000000000) ≤ Real.cos (11971/2048) ∧ Real.cos (11971/2048) ≤ (9056142591/10000000000)) ∧ ((-2120511813/5000000000) ≤ Real.sin (11971/2048) ∧ Real.sin (11971/2048) ≤ (-33928189/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt91 : ((-57734483/500000000) ≤ Real.cos (1727/1024) ∧ Real.cos (1727/1024) ≤ (-1154689659/10000000000)) ∧ ((9933110881/10000000000) ≤ Real.sin (1727/1024) ∧ Real.sin (1727/1024) ≤ (4966555441/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt92 : ((-4632580451/5000000000) ≤ Real.cos (903/256) ∧ Real.cos (903/256) ≤ (-9265160901/10000000000)) ∧ ((-1881275729/5000000000) ≤ Real.sin (903/256) ∧ Real.sin (903/256) ≤ (-3762551457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt93 : ((1060326501/2500000000) ≤ Real.cos (2637/512) ∧ Real.cos (2637/512) ≤ (848261201/2000000000)) ∧ ((-4528005173/5000000000) ≤ Real.sin (2637/512) ∧ Real.sin (2637/512) ≤ (-1811202069/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt94 : ((4747220503/5000000000) ≤ Real.cos (327/1024) ∧ Real.cos (327/1024) ≤ (9494441007/10000000000)) ∧ ((784840349/2500000000) ≤ Real.sin (327/1024) ∧ Real.sin (327/1024) ≤ (3139361397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-123952857/2000000000) ≤ Real.cos (209/128) ∧ Real.cos (209/128) ≤ (-154941071/2500000000)) ∧ ((9980776133/10000000000) ≤ Real.sin (209/128) ∧ Real.sin (209/128) ≤ (4990388067/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((-238116819/250000000) ≤ Real.cos (725/256) ∧ Real.cos (725/256) ≤ (-9524672759/10000000000)) ∧ ((304640917/1000000000) ≤ Real.sin (725/256) ∧ Real.sin (725/256) ≤ (3046409171/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-7010309263/10000000000) ≤ Real.cos (2015/512) ∧ Real.cos (2015/512) ≤ (-3505154631/5000000000)) ∧ ((-7131308719/10000000000) ≤ Real.sin (2015/512) ∧ Real.sin (2015/512) ≤ (-3565654359/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((-4999962027/5000000000) ≤ Real.cos (3213/1024) ∧ Real.cos (3213/1024) ≤ (-9999924053/10000000000)) ∧ ((304479/78125000) ≤ Real.sin (3213/1024) ∧ Real.sin (3213/1024) ≤ (38973313/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp99 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 21 32 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 20 32 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((-356734983/500000000) ≤ Real.cos (1211/512) ∧ Real.cos (1211/512) ≤ (-7134699659/10000000000)) ∧ ((7006858123/10000000000) ≤ Real.sin (1211/512) ∧ Real.sin (1211/512) ≤ (1751714531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp102 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 21 32 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 20 32 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt104 : ((1249962027/1250000000) ≤ Real.cos (3213/512) ∧ Real.cos (3213/512) ≤ (9999696217/10000000000)) ∧ ((-77946033/10000000000) ≤ Real.sin (3213/512) ∧ Real.sin (3213/512) ≤ (-4871627/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp105 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 21 32 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 20 32 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt107 : ((-9931994079/10000000000) ≤ Real.cos (6195/2048) ∧ Real.cos (6195/2048) ≤ (-4965997039/5000000000)) ∧ ((582128343/5000000000) ≤ Real.sin (6195/2048) ∧ Real.sin (6195/2048) ≤ (1164256687/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp108 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 21 32 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 20 32 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((7107337427/10000000000) ≤ Real.cos (5635/1024) ∧ Real.cos (5635/1024) ≤ (1776834357/2500000000)) ∧ ((-3517305599/5000000000) ≤ Real.sin (5635/1024) ∧ Real.sin (5635/1024) ≤ (-7034611197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp111 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 21 32 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 20 32 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt113 : ((506145183/2000000000) ≤ Real.cos (2693/2048) ∧ Real.cos (2693/2048) ≤ (632681479/2500000000)) ∧ ((9674472923/10000000000) ≤ Real.sin (2693/2048) ∧ Real.sin (2693/2048) ≤ (2418618231/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 21 32 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 20 32 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((-9999256039/10000000000) ≤ Real.cos (6409/2048) ∧ Real.cos (6409/2048) ≤ (-4999628019/5000000000)) ∧ ((60989099/5000000000) ≤ Real.sin (6409/2048) ∧ Real.sin (6409/2048) ≤ (121978199/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 21 32 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 20 32 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt119 : ((90393923/5000000000) ≤ Real.cos (1211/256) ∧ Real.cos (1211/256) ≤ (180787847/10000000000)) ∧ ((-1999673131/2000000000) ≤ Real.sin (1211/256) ∧ Real.sin (1211/256) ≤ (-4999182827/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp120 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 21 32 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 20 32 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt122 : ((-1999799241/2000000000) ≤ Real.cos (6463/2048) ∧ Real.cos (6463/2048) ≤ (-2499749051/2500000000)) ∧ ((-141685911/10000000000) ≤ Real.sin (6463/2048) ∧ Real.sin (6463/2048) ≤ (-14168591/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt123 : ((-1466713801/2000000000) ≤ Real.cos (4903/2048) ∧ Real.cos (4903/2048) ≤ (-1833392251/2500000000)) ∧ ((6798438471/10000000000) ≤ Real.sin (4903/2048) ∧ Real.sin (4903/2048) ≤ (849804809/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt124 : ((9995990067/10000000000) ≤ Real.cos (29/1024) ∧ Real.cos (29/1024) ≤ (2498997517/2500000000)) ∧ ((283165269/10000000000) ≤ Real.sin (29/1024) ∧ Real.sin (29/1024) ≤ (28316527/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt125 : ((-2493119283/2500000000) ≤ Real.cos (3141/1024) ∧ Real.cos (3141/1024) ≤ (-9972477131/10000000000)) ∧ ((741417463/10000000000) ≤ Real.sin (3141/1024) ∧ Real.sin (3141/1024) ≤ (92677183/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt126 : ((3714578579/5000000000) ≤ Real.cos (5683/1024) ∧ Real.cos (5683/1024) ≤ (7429157159/10000000000)) ∧ ((-1673462427/2500000000) ≤ Real.sin (5683/1024) ∧ Real.sin (5683/1024) ≤ (-6693849707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt127 : ((507903033/2500000000) ≤ Real.cos (1399/1024) ∧ Real.cos (1399/1024) ≤ (2031612133/10000000000)) ∧ ((4895726507/5000000000) ≤ Real.sin (1399/1024) ∧ Real.sin (1399/1024) ≤ (1958290603/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt128 : ((-4995383013/5000000000) ≤ Real.cos (3261/1024) ∧ Real.cos (3261/1024) ≤ (-399630641/400000000)) ∧ ((-429644297/10000000000) ≤ Real.sin (3261/1024) ∧ Real.sin (3261/1024) ≤ (-53705537/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt129 : ((95139451/1250000000) ≤ Real.cos (9807/2048) ∧ Real.cos (9807/2048) ≤ (761115609/10000000000)) ∧ ((-4985496541/5000000000) ≤ Real.sin (9807/2048) ∧ Real.sin (9807/2048) ≤ (-9970993081/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt130 : ((499099047/500000000) ≤ Real.cos (12745/2048) ∧ Real.cos (12745/2048) ≤ (9981980941/10000000000)) ∧ ((-60004709/1000000000) ≤ Real.sin (12745/2048) ∧ Real.sin (12745/2048) ≤ (-600047089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 21 32 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 20 32 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((-9999855279/10000000000) ≤ Real.cos (6445/2048) ∧ Real.cos (6445/2048) ≤ (-4999927639/5000000000)) ∧ ((-6724971/1250000000) ≤ Real.sin (6445/2048) ∧ Real.sin (6445/2048) ≤ (-53799767/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 22 32 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 21 32 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt136 : ((-904571257/1250000000) ≤ Real.cos (2437/1024) ∧ Real.cos (2437/1024) ≤ (-1447314011/2000000000)) ∧ ((3450798959/5000000000) ≤ Real.sin (2437/1024) ∧ Real.sin (2437/1024) ≤ (6901597919/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 22 32 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 21 32 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt139 : ((9999472463/10000000000) ≤ Real.cos (12889/2048) ∧ Real.cos (12889/2048) ≤ (624967029/625000000)) ∧ ((51357717/5000000000) ≤ Real.sin (12889/2048) ∧ Real.sin (12889/2048) ≤ (20543087/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp140 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 22 32 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 21 32 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt142 : ((-622140501/625000000) ≤ Real.cos (3119/1024) ∧ Real.cos (3119/1024) ≤ (-1990849603/2000000000)) ∧ ((191096463/2000000000) ≤ Real.sin (3119/1024) ∧ Real.sin (3119/1024) ≤ (238870579/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp143 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 22 32 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((5:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5834733/16777216) :=
  rpow_hi 5 (by norm_num) (21/32) 21 32 (5834733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt145 : ((7270244033/10000000000) ≤ Real.cos (5659/1024) ∧ Real.cos (5659/1024) ≤ (3635122017/5000000000)) ∧ ((-3433058101/5000000000) ≤ Real.sin (5659/1024) ∧ Real.sin (5659/1024) ≤ (-6866116201/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp146 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 22 32 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((6:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1294191/4194304) :=
  rpow_hi 6 (by norm_num) (21/32) 21 32 (1294191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt148 : ((2284295679/10000000000) ≤ Real.cos (2745/2048) ∧ Real.cos (2745/2048) ≤ (892303/3906250)) ∧ ((9735604411/10000000000) ≤ Real.sin (2745/2048) ∧ Real.sin (2745/2048) ≤ (2433901103/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp149 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 22 32 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((7:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (4678693/16777216) :=
  rpow_hi 7 (by norm_num) (21/32) 21 32 (4678693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt151 : ((-999877793/1000000000) ≤ Real.cos (3233/1024) ∧ Real.cos (3233/1024) ≤ (-9998777929/10000000000)) ∧ ((-156332721/10000000000) ≤ Real.sin (3233/1024) ∧ Real.sin (3233/1024) ≤ (-1954159/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp152 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 22 32 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((8:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2143075/8388608) :=
  rpow_hi 8 (by norm_num) (21/32) 21 32 (2143075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt154 : ((117177961/2500000000) ≤ Real.cos (9747/2048) ∧ Real.cos (9747/2048) ≤ (93742369/2000000000)) ∧ ((-9989009421/10000000000) ≤ Real.sin (9747/2048) ∧ Real.sin (9747/2048) ≤ (-499450471/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp155 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 22 32 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((9:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (991833/4194304) :=
  rpow_hi 9 (by norm_num) (21/32) 21 32 (991833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt157 : ((2489811107/2500000000) ≤ Real.cos (12683/2048) ∧ Real.cos (12683/2048) ≤ (9959244429/10000000000)) ∧ ((-180382973/2000000000) ≤ Real.sin (12683/2048) ∧ Real.sin (12683/2048) ≤ (-56369679/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp158 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 22 32 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((10:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (231393/1048576) :=
  rpow_hi 10 (by norm_num) (21/32) 21 32 (231393/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt160 : ((445884927/1250000000) ≤ Real.cos (1235/1024) ∧ Real.cos (1235/1024) ≤ (3567079417/10000000000)) ∧ ((2335539879/2500000000) ≤ Real.sin (1235/1024) ∧ Real.sin (1235/1024) ≤ (9342159517/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp161 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 22 32 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((11:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3477813/16777216) :=
  rpow_hi 11 (by norm_num) (21/32) 21 32 (3477813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt163 : ((-4997323129/5000000000) ≤ Real.cos (6501/2048) ∧ Real.cos (6501/2048) ≤ (-9994646257/10000000000)) ∧ ((-327179127/10000000000) ≤ Real.sin (6501/2048) ∧ Real.sin (6501/2048) ≤ (-163589563/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt164 : ((-1505913303/2000000000) ≤ Real.cos (4963/2048) ∧ Real.cos (4963/2048) ≤ (-3764783257/5000000000)) ∧ ((3290350593/5000000000) ≤ Real.sin (4963/2048) ∧ Real.sin (4963/2048) ≤ (6580701187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt165 : ((4989460239/5000000000) ≤ Real.cos (133/2048) ∧ Real.cos (133/2048) ≤ (9978920479/10000000000)) ∧ ((648957687/10000000000) ≤ Real.sin (133/2048) ∧ Real.sin (133/2048) ≤ (81119711/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt166 : ((-9994966657/10000000000) ≤ Real.cos (6369/2048) ∧ Real.cos (6369/2048) ≤ (-78085677/78125000)) ∧ ((158620243/5000000000) ≤ Real.sin (6369/2048) ∧ Real.sin (6369/2048) ≤ (317240487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt167 : ((3868875019/5000000000) ≤ Real.cos (11463/2048) ∧ Real.cos (11463/2048) ≤ (7737750039/10000000000)) ∧ ((-6334605303/10000000000) ≤ Real.sin (11463/2048) ∧ Real.sin (11463/2048) ≤ (-3167302651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt168 : ((763579647/5000000000) ≤ Real.cos (2903/2048) ∧ Real.cos (2903/2048) ≤ (305431859/2000000000)) ∧ ((4941350637/5000000000) ≤ Real.sin (2903/2048) ∧ Real.sin (2903/2048) ≤ (395308051/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt169 : ((-4976172741/5000000000) ≤ Real.cos (3317/1024) ∧ Real.cos (3317/1024) ≤ (-9952345481/10000000000)) ∧ ((-975099701/10000000000) ≤ Real.sin (3317/1024) ∧ Real.sin (3317/1024) ≤ (-9750997/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt170 : ((1334035369/10000000000) ≤ Real.cos (9925/2048) ∧ Real.cos (9925/2048) ≤ (133403537/1000000000)) ∧ ((-396424721/400000000) ≤ Real.sin (9925/2048) ∧ Real.sin (9925/2048) ≤ (-1238827253/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt171 : ((9999998719/10000000000) ≤ Real.cos (12869/2048) ∧ Real.cos (12869/2048) ≤ (7812499/7812500)) ∧ ((506099/1000000000) ≤ Real.sin (12869/2048) ∧ Real.sin (12869/2048) ≤ (5060991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (14093/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (14093/1024) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4884261607821916781/512000000000000000) := imul_nn (2437452060435772731/256000000000000000) (4884261607821916781/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (848757/262144) (853643/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3325/1024) (2443/262144) (by norm_num) hx2
  have hc2r : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9934180469/10000000000) := cos_encl2 _ (3325/1024) (isub (-4977117721/5000000000) (-9934180469/10000000000) (imul_py (-9944423873/10000000000) (-4971996019/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-9811569/10000000000) (9811569/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-960101007/10000000000) := sin_encl2 _ (3325/1024) (iadd (-45819879/400000000) (-960101007/10000000000) (imul_py (-1052821851/10000000000) (-1052776131/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-23168781/2500000000) (23168781/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9934180469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-960101007/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3297930071/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1627915257/2500000000) := imul_px (-3297930071/5000000000) (-1627915257/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-9487843/125000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-314663717/5000000000) := imul_px (-9487843/125000000) (-314663717/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1702069929/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (872084743/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-9487843/125000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-314663717/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15482742984212202907/1024000000000000000) := imul_nn (3863270113098131437/256000000000000000) (15482742984212202907/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323579/524288) (1338821/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (325/128) (7621/524288) (by norm_num) hx3
  have hc3r : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1019474229/1250000000) := cos_encl2 _ (325/128) (isub (-32505557/39062500) (-1019474229/1250000000) (imul_py (-329561737/400000000) (-8238172999/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-82379167/10000000000) (82379167/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893525421/5000000000) := sin_encl2 _ (325/128) (iadd (221877129/400000000) (2893525421/5000000000) (imul_nn (5666690169/10000000000) (2833644449/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-14970243/1250000000) (14970243/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1019474229/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2893525421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-866836049/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4175613997/10000000000) := imul_px (-866836049/2000000000) (-4175613997/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (283992357/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1507081341/5000000000) := imul_nn (283992357/1000000000) (1507081341/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-930040387/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-27491001/400000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (208089613/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (149052203/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (976852321563757627/51200000000000000) := imul_nn (4874904120874815807/256000000000000000) (976852321563757627/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (202413/1048576) (240979/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (433/2048) (19283/1048576) (by norm_num) hx4
  have hc4r : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907959289/5000000000) := cos_encl2 _ (433/2048) (isub (9737082219/10000000000) (4907959289/5000000000) (imul_nn (9775673771/10000000000) (4888663513/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-602993/156250000) (602993/156250000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1139171793/5000000000) := sin_encl2 _ (433/2048) (iadd (1918384483/10000000000) (1139171793/5000000000) (imul_nn (524546653/2500000000) (2098541457/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-179802129/10000000000) (179802129/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4907959289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1139171793/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4183582729/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2154904269/5000000000) := imul_nn (4183582729/10000000000) (2154904269/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (206060707/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1000336807/10000000000) := imul_nn (206060707/2500000000) (1000336807/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1626771171/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3622533513/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1452569479/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (677034411/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2268180849994631407/102400000000000000) := imul_nn (11319176838142463511/512000000000000000) (2268180849994631407/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3416199/1048576) (3460985/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1679/512) (22393/1048576) (by norm_num) hx5
  have hc5r : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1974752797/2000000000) := cos_encl2 _ (1679/512) (isub (-9934652217/10000000000) (-1974752797/2000000000) (imul_py (-4952668733/5000000000) (-618942421/625000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-29314751/10000000000) (29314751/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534557/39062500) := sin_encl2 _ (1679/512) (iadd (-316845807/2000000000) (-4534557/39062500) (imul_py (-1372694323/10000000000) (-171547663/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-26441839/1250000000) (26441839/1250000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1974752797/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534557/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-382066871/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3702948693/10000000000) := imul_px (-382066871/1000000000) (-3702948693/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-152315707/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-435351237/10000000000) := imul_px (-152315707/2500000000) (-435351237/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-17722699/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-4020759/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (229587613/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1474910409/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5050253239968704377/204800000000000000) := imul_nn (12601444347074341993/512000000000000000) (5050253239968704377/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6042291/1048576) (6092109/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5925/1024) (24909/1048576) (by norm_num) hx6
  have hc6r : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8903191499/10000000000) := cos_encl2 _ (5925/1024) (isub (8674165551/10000000000) (8903191499/10000000000) (imul_nn (8787438479/10000000000) (8789918571/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3539779/312500000) (3539779/312500000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2279108619/5000000000) := sin_encl2 _ (5925/1024) (iadd (-4977172969/10000000000) (-2279108619/5000000000) (imul_py (-2384183903/5000000000) (-4767022401/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-208805163/10000000000) (208805163/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8903191499/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2279108619/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (363874479/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3072689199/10000000000) := imul_nn (363874479/1250000000) (3072689199/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-107358311/625000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1529709261/10000000000) := imul_px (-107358311/625000000) (-1529709261/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (292983683/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2992274019/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (289071577/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1420111557/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6855927932662270743/256000000000000000) := imul_nn (13685586078299447507/512000000000000000) (6855927932662270743/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (837227/524288) (864149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3323/2048) (13461/524288) (by norm_num) hx7
  have hc7r : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816701/10000000000) := cos_encl2 _ (3323/2048) (isub (-386897937/5000000000) (-260816701/10000000000) (imul_py (-258695777/5000000000) (-517221021/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-1602527/62500000) (1602527/62500000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1999978053/2000000000) := sin_encl2 _ (3323/2048) (iadd (4985015413/5000000000) (1999978053/2000000000) (imul_nn (9983314761/10000000000) (998660633/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2656787/2000000000) (2656787/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-260816701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1999978053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-121848359/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-4980049/625000000) := imul_px (-121848359/5000000000) (-4980049/625000000) hp7 hc7 (by norm_num)
  have hi7 : (60917869/200000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (49208319/156250000) := imul_nn (60917869/200000000) (49208319/156250000) hp7 hs7 (by norm_num)
  have hS7 : (1050086373/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (582518647/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (906009151/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4569443973/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29305569646906485611/1024000000000000000) := imul_nn (14624712362627710733/512000000000000000) (29305569646906485611/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (449709/131072) (456915/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7083/2048) (3603/131072) (by norm_num) hx8
  have hc8r : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1882559501/2000000000) := cos_encl2 _ (7083/2048) (isub (-9587711277/10000000000) (-1882559501/2000000000) (imul_py (-4751024699/5000000000) (-1187307423/1250000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-85661879/10000000000) (85661879/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1426940247/5000000000) := sin_encl2 _ (7083/2048) (iadd (-3377455997/10000000000) (-1426940247/5000000000) (imul_py (-311625693/1000000000) (-3115079561/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-261199067/10000000000) (261199067/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1882559501/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1426940247/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2789365729/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1325464387/5000000000) := imul_px (-2789365729/10000000000) (-1325464387/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-982607813/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-160747831/2000000000) := imul_px (-982607813/10000000000) (-160747831/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-689192983/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (261664461/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2641428791/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1882852409/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30965485968411905323/1024000000000000000) := imul_nn (3863270113099763093/128000000000000000) (30965485968411905323/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1323579/262144) (1338821/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (325/64) (7621/262144) (by norm_num) hx9
  have hc9r : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1923928763/5000000000) := cos_encl2 _ (325/64) (isub (3303365777/10000000000) (1923928763/5000000000) (imul_nn (3574855991/10000000000) (223522957/625000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-135745107/5000000000) (135745107/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2307672511/2500000000) := sin_encl2 _ (325/64) (iadd (-9442579329/10000000000) (-2307672511/2500000000) (imul_py (-1867721573/2000000000) (-2333665377/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-12996433/1250000000) (12996433/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1923928763/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2307672511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (86589441/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (130481131/1250000000) := imul_nn (86589441/1000000000) (130481131/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-2561588461/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-604898417/2500000000) := imul_px (-2561588461/10000000000) (-604898417/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (176701427/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1305513509/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (7984033/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (26922223/200000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16225165857788830617/512000000000000000) := imul_nn (1619408095902054263/51200000000000000) (16225165857788830617/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (287489/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (499/2048) (32001/1048576) (by norm_num) hx10
  have hc10r : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (391130353/400000000) := cos_encl2 _ (499/2048) (isub (9626488349/10000000000) (391130353/400000000) (imul_nn (9700113909/10000000000) (1940926653/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1840639/250000000) (1840639/250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (677164523/2500000000) := sin_encl2 _ (499/2048) (iadd (2115192301/10000000000) (677164523/2500000000) (imul_nn (120568173/500000000) (2412486933/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-296171159/10000000000) (296171159/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (391130353/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (677164523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1183212271/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (311473997/1250000000) := imul_nn (1183212271/5000000000) (311473997/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (259982809/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (138049373/2000000000) := imul_nn (259982809/5000000000) (138049373/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2543125969/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (759461097/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (149951487/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (407271603/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (8432198726792176661/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33793538079560013459/1024000000000000000) := imul_nn (8432198726792176661/256000000000000000) (33793538079560013459/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1596295/1048576) (1663097/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3183/2048) (33401/1048576) (by norm_num) hx11
  have hc11r : (-1220909/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (121114087/2500000000) := cos_encl2 _ (3183/2048) (isub (-1220909/80000000) (121114087/2500000000) (imul_nn (82939631/5000000000) (165963461/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-318492887/10000000000) (318492887/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9988263579/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10003909259/10000000000) := sin_encl2 _ (3183/2048) (iadd (9988263579/10000000000) (10003909259/10000000000) (imul_nn (4996775063/5000000000) (1249827839/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-5286547/10000000000) (5286547/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1220909/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (121114087/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9988263579/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (10003909259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-36750793/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (58330817/5000000000) := imul_px (-36750793/10000000000) (58330817/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (579203327/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2409035197/10000000000) := imul_nn (579203327/2500000000) (2409035197/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (313296897/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3913967119/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (364577407/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1111348303/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (17476348467952414079/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35019789415474869049/1024000000000000000) := imul_nn (17476348467952414079/512000000000000000) (35019789415474869049/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2849571/1048576) (2918621/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5633/2048) (34525/1048576) (by norm_num) hx12
  have hc12r : (-9370401843/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4557179757/5000000000) := cos_encl2 _ (5633/2048) (isub (-9370401843/10000000000) (-4557179757/5000000000) (imul_py (-1155610783/1250000000) (-9239875093/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-125515579/10000000000) (125515579/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (70112729/200000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (514561219/1250000000) := sin_encl2 _ (5633/2048) (iadd (70112729/200000000) (514561219/1250000000) (imul_nn (3810029931/10000000000) (3812096271/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-304393481/10000000000) (304393481/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9370401843/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4557179757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (70112729/200000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (514561219/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2142864403/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-400986563/2000000000) := imul_px (-2142864403/10000000000) (-400986563/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (385576493/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (941376849/10000000000) := imul_nn (385576493/5000000000) (941376849/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (363510773/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (29828661/156250000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1843886121/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5386770061/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (18039288831020392767/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3614783129471802599/102400000000000000) := imul_nn (18039288831020392767/512000000000000000) (3614783129471802599/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4002473/1048576) (4073815/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7887/2048) (35671/1048576) (by norm_num) hx13
  have hc13r : (-1952151869/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28753893/39062500) := cos_encl2 _ (7887/2048) (isub (-1952151869/2500000000) (-28753893/39062500) (imul_py (-3793498537/5000000000) (-758260701/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-110805201/5000000000) (110805201/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6772503609/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6252537407/10000000000) := sin_encl2 _ (7887/2048) (iadd (-6772503609/10000000000) (-6252537407/10000000000) (imul_py (-6514405223/10000000000) (-6510635793/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-129049193/5000000000) (129049193/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1952151869/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-28753893/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6772503609/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6252537407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-170282513/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1542151713/10000000000) := imul_px (-170282513/1000000000) (-1542151713/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-738440841/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-654963029/5000000000) := imul_px (-738440841/5000000000) (-654963029/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1339314357/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (366882591/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (6909033/31250000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (4076844003/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3359679/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3501117/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (232006127489718907/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4649029368285053767/128000000000000000) := imul_nn (232006127489718907/6400000000000000) (4649029368285053767/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5069483/1048576) (5142869/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (9973/2048) (36693/1048576) (by norm_num) hx14
  have hc14r : (304838593/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (955771263/5000000000) := cos_encl2 _ (9973/2048) (isub (304838593/2500000000) (955771263/5000000000) (imul_nn (156496907/1000000000) (391481957/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-172807349/5000000000) (172807349/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2482857327/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1963157733/2000000000) := sin_encl2 _ (9973/2048) (iadd (-2482857327/2500000000) (-1963157733/2000000000) (imul_py (-4938316263/5000000000) (-9870585447/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-27398391/5000000000) (27398391/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (304838593/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (955771263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2482857327/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1963157733/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (30522341/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (199453057/5000000000) := imul_nn (30522341/1250000000) (199453057/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-82900753/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-982817979/5000000000) := imul_px (-82900753/400000000) (-982817979/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1095135629/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (153157741/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (27674347/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (422241609/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1610679/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1680297/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (19045717064345238943/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149080279234945487/4000000000000000) := imul_nn (19045717064345238943/512000000000000000) (149080279234945487/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6063463/1048576) (6138521/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (2979/512) (37529/1048576) (by norm_num) hx15
  have hc15r : (2193208507/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9099432903/10000000000) := cos_encl2 _ (2979/512) (isub (2193208507/2500000000) (9099432903/10000000000) (imul_nn (178665417/200000000) (8938996081/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-80218411/5000000000) (80218411/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-192104109/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4159870403/10000000000) := sin_encl2 _ (2979/512) (iadd (-192104109/400000000) (-4159870403/10000000000) (imul_py (-4482672091/10000000000) (-4479801037/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-159965317/5000000000) (159965317/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (2193208507/2500000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9099432903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-192104109/400000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-4159870403/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (210556679/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1822680213/10000000000) := imul_nn (210556679/1250000000) (1822680213/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-192399/2000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-798727977/10000000000) := imul_px (-192399/2000000) (-798727977/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (589317803/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1294234459/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-164724653/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (328120017/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (1548563/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3234253/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (9749808241752887893/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9768523215634461717/256000000000000000) := imul_nn (9749808241752887893/256000000000000000) (9768523215634461717/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (202413/524288) (240979/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (433/1024) (19283/524288) (by norm_num) hx16
  have hc16r : (4481063981/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9270153641/10000000000) := cos_encl2 _ (433/1024) (isub (4481063981/5000000000) (9270153641/10000000000) (imul_nn (9113056851/10000000000) (569951547/625000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-150928889/10000000000) (150928889/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3765450031/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1109756217/2500000000) := sin_encl2 _ (433/1024) (iadd (3765450031/10000000000) (1109756217/2500000000) (imul_nn (51260621/125000000) (4103625219/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-335399649/10000000000) (335399649/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4481063981/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (9270153641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3765450031/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1109756217/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (20680457/125000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (357413557/2000000000) := imul_nn (20680457/125000000) (357413557/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (695113729/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (855739683/10000000000) := imul_nn (695113729/10000000000) (855739683/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2243754363/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4375536703/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (-4015923/312500000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (2168219751/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (746199/4194304) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (97497/524288) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (4981497362185189027/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (39928475657796865323/1024000000000000000) := imul_nn (4981497362185189027/128000000000000000) (39928475657796865323/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (639019/524288) (678357/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (2573/2048) (19669/524288) (by norm_num) hx17
  have hc17r : (2733984319/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1724841799/5000000000) := cos_encl2 _ (2573/2048) (isub (2733984319/10000000000) (1724841799/5000000000) (imul_nn (618149139/2000000000) (1546461111/5000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-11148793/312500000) (11148793/312500000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9386945429/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2406425853/2500000000) := sin_encl2 _ (2573/2048) (iadd (9386945429/10000000000) (2406425853/2500000000) (imul_nn (9502978387/10000000000) (4754835227/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-58016479/5000000000) (58016479/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (2733984319/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (1724841799/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9386945429/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2406425853/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (121599219/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (641505817/10000000000) := imul_nn (121599219/2500000000) (641505817/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1670009921/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (358000643/2000000000) := imul_nn (1670009921/10000000000) (358000643/2000000000) hp17 hs17 (by norm_num)
  have hS17 : (2730151239/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (125426063/250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (308300077/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1979111483/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-509543381/2500000000) (-1066465327/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (21174555093/10000000000) (2723790833/500000000) hT hI17 (by norm_num)
  have e3 := icmul (2067186723/2500000000) (10905598889/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (27405128461/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (32157475111/5000000000) := iadd (27405128461/10000000000) (32157475111/5000000000) (iadd (19136381569/10000000000) (53409351333/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (37502253249/10000000000) (69048027573/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-20100351/125000000) (-602148587/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (28390168657/10000000000) (6086010931/2000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (7674347181/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (10566471749/2500000000) := isub (7674347181/10000000000) (10566471749/2500000000) (isub (9526100459/2500000000) (70656055653/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-260611739/10000000000) (-189998779/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (11469902123/5000000000) (24635268857/10000000000) hT hi17 (by norm_num)
  have hY := iadd (22679192507/10000000000) (12222635039/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6681307087/10000000000) (8828849101/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-727188807/10000000000) (-5218781/80000000) hM hi17 (by norm_num)
  have hYI := isub (916706839/1250000000) (2389009477/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-948296704293/5000000000) (-1889186439513/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12877807617/5000000000) (30105895997/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-12166757041/1000000000) (-22972359559/2500000000) hw hr17 (by norm_num)
  have g2 := imul_nn (268825831/625000000) (5388965063/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-58683178557/5000000000) (-86500473173/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (626372539/5000000000) (1931310741/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-84872707473/2500000000) (-15774800483/500000000) hw hi17 (by norm_num)
  have hZI := isub (158374377369/5000000000) (341422140633/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7303584071/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (26275666021/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4449018201/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (8054539517/2000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7303584071/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4449018201/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (19/32) (39/64) (14093/1024) (97497/524288) (7303584071/5000000000) (4449018201/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (14093/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (14093/1024) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4884261607821916781/512000000000000000) := imul_nn (2437452060435772731/256000000000000000) (4884261607821916781/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (848757/262144) (853643/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3325/1024) (2443/262144) (by norm_num) hx2
  have hc2r : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9934180469/10000000000) := cos_encl2 _ (3325/1024) (isub (-4977117721/5000000000) (-9934180469/10000000000) (imul_py (-9944423873/10000000000) (-4971996019/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-9811569/10000000000) (9811569/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-960101007/10000000000) := sin_encl2 _ (3325/1024) (iadd (-45819879/400000000) (-960101007/10000000000) (imul_py (-1052821851/10000000000) (-1052776131/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-23168781/2500000000) (23168781/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9934180469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-960101007/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6524809639/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-644151751/1000000000) := imul_px (-6524809639/10000000000) (-644151751/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-93856401/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-77818541/1250000000) := imul_px (-93856401/1250000000) (-77818541/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (3475190361/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (355848249/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-93856401/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-77818541/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp50 rp51 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15482742984212202907/1024000000000000000) := imul_nn (3863270113098131437/256000000000000000) (15482742984212202907/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323579/524288) (1338821/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (325/128) (7621/524288) (by norm_num) hx3
  have hc3r : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1019474229/1250000000) := cos_encl2 _ (325/128) (isub (-32505557/39062500) (-1019474229/1250000000) (imul_py (-329561737/400000000) (-8238172999/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-82379167/10000000000) (82379167/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893525421/5000000000) := sin_encl2 _ (325/128) (iadd (221877129/400000000) (2893525421/5000000000) (imul_nn (5666690169/10000000000) (2833644449/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-14970243/1250000000) (14970243/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1019474229/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2893525421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4260415307/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4104547647/10000000000) := imul_px (-4260415307/10000000000) (-4104547647/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (34894873/125000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2962863587/10000000000) := imul_nn (34894873/125000000) (2962863587/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-392612473/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-546065157/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (255092329/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2340315259/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (976852321563757627/51200000000000000) := imul_nn (4874904120874815807/256000000000000000) (976852321563757627/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (202413/1048576) (240979/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (433/2048) (19283/1048576) (by norm_num) hx4
  have hc4r : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907959289/5000000000) := cos_encl2 _ (433/2048) (isub (9737082219/10000000000) (4907959289/5000000000) (imul_nn (9775673771/10000000000) (4888663513/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-602993/156250000) (602993/156250000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1139171793/5000000000) := sin_encl2 _ (433/2048) (iadd (1918384483/10000000000) (1139171793/5000000000) (imul_nn (524546653/2500000000) (2098541457/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-179802129/10000000000) (179802129/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4907959289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1139171793/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (32751499/80000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (263591129/625000000) := imul_nn (32751499/80000000) (263591129/625000000) hp4 hc4 (by norm_num)
  have hi4 : (806581043/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (978901613/10000000000) := imul_nn (806581043/10000000000) (978901613/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3308712429/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3671392907/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (113892787/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (414902109/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp54 rp55 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2268180849994631407/102400000000000000) := imul_nn (11319176838142463511/512000000000000000) (2268180849994631407/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3416199/1048576) (3460985/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1679/512) (22393/1048576) (by norm_num) hx5
  have hc5r : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1974752797/2000000000) := cos_encl2 _ (1679/512) (isub (-9934652217/10000000000) (-1974752797/2000000000) (imul_py (-4952668733/5000000000) (-618942421/625000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-29314751/10000000000) (29314751/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534557/39062500) := sin_encl2 _ (1679/512) (iadd (-316845807/2000000000) (-4534557/39062500) (imul_py (-1372694323/10000000000) (-171547663/1250000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-26441839/1250000000) (26441839/1250000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1974752797/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534557/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3725786513/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1805495167/5000000000) := imul_px (-3725786513/10000000000) (-1805495167/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-594132441/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-424539803/10000000000) := imul_px (-594132441/10000000000) (-424539803/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-104268521/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (60402573/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1126593617/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2894677069/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5050253239968704377/204800000000000000) := imul_nn (12601444347074341993/512000000000000000) (5050253239968704377/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6042291/1048576) (6092109/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5925/1024) (24909/1048576) (by norm_num) hx6
  have hc6r : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8903191499/10000000000) := cos_encl2 _ (5925/1024) (isub (8674165551/10000000000) (8903191499/10000000000) (imul_nn (8787438479/10000000000) (8789918571/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-3539779/312500000) (3539779/312500000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2279108619/5000000000) := sin_encl2 _ (5925/1024) (iadd (-4977172969/10000000000) (-2279108619/5000000000) (imul_py (-2384183903/5000000000) (-4767022401/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-208805163/10000000000) (208805163/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8903191499/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2279108619/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1415314561/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (597571633/2000000000) := imul_nn (1415314561/5000000000) (597571633/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-66812387/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1487477081/10000000000) := imul_px (-66812387/400000000) (-1487477081/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1206777519/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1524130369/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (582877559/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (351799997/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6855927932662270743/256000000000000000) := imul_nn (13685586078299447507/512000000000000000) (6855927932662270743/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (837227/524288) (864149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3323/2048) (13461/524288) (by norm_num) hx7
  have hc7r : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816701/10000000000) := cos_encl2 _ (3323/2048) (isub (-386897937/5000000000) (-260816701/10000000000) (imul_py (-258695777/5000000000) (-517221021/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-1602527/62500000) (1602527/62500000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1999978053/2000000000) := sin_encl2 _ (3323/2048) (iadd (4985015413/5000000000) (1999978053/2000000000) (imul_nn (9983314761/10000000000) (998660633/1000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-2656787/2000000000) (2656787/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-260816701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1999978053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-59099669/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-77294553/10000000000) := imul_px (-59099669/2500000000) (-77294553/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (590935379/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3055018637/10000000000) := imul_nn (590935379/2000000000) (3055018637/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1088578181/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (594193237/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1768777227/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (35697749/80000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp60 rp61 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29305569646906485611/1024000000000000000) := imul_nn (14624712362627710733/512000000000000000) (29305569646906485611/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (449709/131072) (456915/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7083/2048) (3603/131072) (by norm_num) hx8
  have hc8r : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1882559501/2000000000) := cos_encl2 _ (7083/2048) (isub (-9587711277/10000000000) (-1882559501/2000000000) (imul_py (-4751024699/5000000000) (-1187307423/1250000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-85661879/10000000000) (85661879/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1426940247/5000000000) := sin_encl2 _ (7083/2048) (iadd (-3377455997/10000000000) (-1426940247/5000000000) (imul_py (-311625693/1000000000) (-3115079561/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-261199067/10000000000) (261199067/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1882559501/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1426940247/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2700192647/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2566180463/10000000000) := imul_px (-2700192647/10000000000) (-2566180463/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-951194877/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-155608837/2000000000) := imul_px (-951194877/10000000000) (-155608837/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-104607257/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (202392861/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2586359577/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (92104361/250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp62 rp63 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30965485968411905323/1024000000000000000) := imul_nn (3863270113099763093/128000000000000000) (30965485968411905323/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1323579/262144) (1338821/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (325/64) (7621/262144) (by norm_num) hx9
  have hc9r : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1923928763/5000000000) := cos_encl2 _ (325/64) (isub (3303365777/10000000000) (1923928763/5000000000) (imul_nn (3574855991/10000000000) (223522957/625000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-135745107/5000000000) (135745107/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2307672511/2500000000) := sin_encl2 _ (325/64) (iadd (-9442579329/10000000000) (-2307672511/2500000000) (imul_py (-1867721573/2000000000) (-2333665377/2500000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-12996433/1250000000) (12996433/1250000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1923928763/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2307672511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (836671311/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1008620401/10000000000) := imul_nn (836671311/10000000000) (1008620401/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-123756897/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2337934721/10000000000) := imul_px (-123756897/500000000) (-2337934721/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (156817513/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1413406123/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (111221637/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1346239719/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16225165857788830617/512000000000000000) := imul_nn (1619408095902054263/51200000000000000) (16225165857788830617/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (287489/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (499/2048) (32001/1048576) (by norm_num) hx10
  have hc10r : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (391130353/400000000) := cos_encl2 _ (499/2048) (isub (9626488349/10000000000) (391130353/400000000) (imul_nn (9700113909/10000000000) (1940926653/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1840639/250000000) (1840639/250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (677164523/2500000000) := sin_encl2 _ (499/2048) (iadd (2115192301/10000000000) (677164523/2500000000) (imul_nn (120568173/500000000) (2412486933/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-296171159/10000000000) (296171159/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (391130353/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (677164523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2282798477/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (96149453/400000000) := imul_nn (2282798477/10000000000) (96149453/400000000) hp10 hc10 (by norm_num)
  have hi10 : (62698847/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (332927363/5000000000) := imul_nn (62698847/1250000000) (332927363/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2596433503/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (238571403/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (612812413/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (402418889/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp66 rp67 h1 h2
  have hx11r : (8432198726792176661/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33793538079560013459/1024000000000000000) := imul_nn (8432198726792176661/256000000000000000) (33793538079560013459/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1596295/1048576) (1663097/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3183/2048) (33401/1048576) (by norm_num) hx11
  have hc11r : (-1220909/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (121114087/2500000000) := cos_encl2 _ (3183/2048) (isub (-1220909/80000000) (121114087/2500000000) (imul_nn (82939631/5000000000) (165963461/10000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-318492887/10000000000) (318492887/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9988263579/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10003909259/10000000000) := sin_encl2 _ (3183/2048) (iadd (9988263579/10000000000) (10003909259/10000000000) (imul_nn (4996775063/5000000000) (1249827839/1250000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-5286547/10000000000) (5286547/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1220909/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (121114087/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9988263579/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (10003909259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-884983/250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (351161/31250000) := imul_px (-884983/250000000) (351161/31250000) hp11 hc11 (by norm_num)
  have hi11 : (2231614999/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1160222681/5000000000) := imul_nn (2231614999/10000000000) (1160222681/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2561034183/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (245594623/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (711106853/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4332539807/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp68 rp69 h1 h2
  have hx12r : (17476348467952414079/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35019789415474869049/1024000000000000000) := imul_nn (17476348467952414079/512000000000000000) (35019789415474869049/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2849571/1048576) (2918621/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5633/2048) (34525/1048576) (by norm_num) hx12
  have hc12r : (-9370401843/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4557179757/5000000000) := cos_encl2 _ (5633/2048) (isub (-9370401843/10000000000) (-4557179757/5000000000) (imul_py (-1155610783/1250000000) (-9239875093/10000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-125515579/10000000000) (125515579/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (70112729/200000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (514561219/1250000000) := sin_encl2 _ (5633/2048) (iadd (70112729/200000000) (514561219/1250000000) (imul_nn (3810029931/10000000000) (3812096271/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-304393481/10000000000) (304393481/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9370401843/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4557179757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (70112729/200000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (514561219/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-515314641/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-192857951/1000000000) := imul_px (-515314641/2500000000) (-192857951/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (741785379/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (36221071/400000000) := imul_nn (741785379/10000000000) (36221071/400000000) hp12 hs12 (by norm_num)
  have hS12 : (499775619/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1000467229/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3586212791/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2619033291/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3376797/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (878721/4194304) := rpow_mid 13 (by norm_num) rp70 rp71 h1 h2
  have hx13r : (18039288831020392767/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3614783129471802599/102400000000000000) := imul_nn (18039288831020392767/512000000000000000) (3614783129471802599/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4002473/1048576) (4073815/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7887/2048) (35671/1048576) (by norm_num) hx13
  have hc13r : (-1952151869/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28753893/39062500) := cos_encl2 _ (7887/2048) (isub (-1952151869/2500000000) (-28753893/39062500) (imul_py (-3793498537/5000000000) (-758260701/1000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-110805201/5000000000) (110805201/5000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6772503609/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6252537407/10000000000) := sin_encl2 _ (7887/2048) (iadd (-6772503609/10000000000) (-6252537407/10000000000) (imul_py (-6514405223/10000000000) (-6510635793/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-129049193/5000000000) (129049193/5000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1952151869/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-28753893/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6772503609/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6252537407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-204491239/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-370392073/2500000000) := imul_px (-204491239/1250000000) (-370392073/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-177357827/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1258465621/10000000000) := imul_px (-177357827/1250000000) (-1258465621/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1136154293/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (259683083/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (86694007/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3979600961/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3223959/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (839921/4194304) := rpow_mid 14 (by norm_num) rp72 rp73 h1 h2
  have hx14r : (232006127489718907/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4649029368285053767/128000000000000000) := imul_nn (232006127489718907/6400000000000000) (4649029368285053767/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5069483/1048576) (5142869/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (9973/2048) (36693/1048576) (by norm_num) hx14
  have hc14r : (304838593/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (955771263/5000000000) := cos_encl2 _ (9973/2048) (isub (304838593/2500000000) (955771263/5000000000) (imul_nn (156496907/1000000000) (391481957/2500000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-172807349/5000000000) (172807349/5000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2482857327/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1963157733/2000000000) := sin_encl2 _ (9973/2048) (iadd (-2482857327/2500000000) (-1963157733/2000000000) (imul_py (-4938316263/5000000000) (-9870585447/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-27398391/5000000000) (27398391/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (304838593/2500000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (955771263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2482857327/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1963157733/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (23431471/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (382791689/10000000000) := imul_nn (23431471/1000000000) (382791689/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1988796243/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1886230719/10000000000) := imul_px (-1988796243/10000000000) (-1886230719/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-901839583/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (180431571/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (44638483/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1046685121/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have e1 := imul_nx (-352405413/10000000000) (688049/19531250) hM hS14 (by norm_num)
  have e2 := imul_nn (2452675397/10000000000) (28810416817/10000000000) hT hI14 (by norm_num)
  have e3 := icmul (164020297/500000000) (2679541823/5000000000) (((14:ℕ)):ℝ) (by positivity) hr14 (by norm_num)
  have hPR : (1345168981/2500000000) ≤ PRe 14 σ t ∧ PRe 14 σ t ≤ (34521781551/10000000000) := iadd (1345168981/2500000000) (34521781551/10000000000) (iadd (65633437/312500000) (5832539581/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6205871701/5000000000) (12416123683/10000000000) hT hS14 (by norm_num)
  have f2 := imul_py (-817722751/10000000000) (-16739431/2500000000) hM hI14 (by norm_num)
  have f3 := icmul (-13921573701/5000000000) (-13203615033/5000000000) (((14:ℕ)):ℝ) (by positivity) hi14 (by norm_num)
  have hPI : (3515611097/2500000000) ≤ PIm 14 σ t ∧ PIm 14 σ t ≤ (10269248459/2500000000) := isub (3515611097/2500000000) (10269248459/2500000000) (isub (-6172392839/5000000000) (6616923217/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-37382001/2500000000) (-5491751/625000000) hM hr14 (by norm_num)
  have u2 := imul_px (-6842799183/2500000000) (-1036395363/400000000) hT hi14 (by norm_num)
  have hY := iadd (-107502831/39062500) (-25997752091/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3218623741/10000000000) (658530673/1250000000) hT hr14 (by norm_num)
  have v2 := imul_nx (707336519/10000000000) (776873533/10000000000) hM hi14 (by norm_num)
  have hYI := isub (38152347/156250000) (912181773/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-948279614449/5000000000) (-944576129913/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (30048217773/10000000000) (17203369141/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-18149677763/2500000000) (-4426561639/1000000000) hw hr14 (by norm_num)
  have g2 := imul_px (-6842799183/10000000000) (-5667787141/10000000000) hwi hi14 (by norm_num)
  have hZ := iadd (-15888302047/2000000000) (-49933403531/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (704073943/10000000000) (658530673/5000000000) hwi hr14 (by norm_num)
  have g4 := imul_nx (71267540507/2000000000) (188593493453/5000000000) hw hi14 (by norm_num)
  have hZI := isub (-376482912963/10000000000) (-355020641189/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4476671459/2500000000) ≤ PRe2 14 σ t ∧ PRe2 14 σ t ≤ (47984921279/10000000000) := PRe2_encl 14 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4770510117/5000000000) ≤ PIm2 14 σ t ∧ PIm2 14 σ t ≤ (3774290063/1000000000) := PIm2_encl 14 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4476671459/2500000000)^2 ≤ PRe2 14 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4770510117/5000000000)^2 ≤ PIm2 14 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 14 σ t (39/64) (5/8) (14093/1024) (839921/4194304) (4476671459/2500000000) (4770510117/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp14.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (14093/1024) ≤ t) (h4 : t ≤ (28213/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14093/1024) ≤ t ∧ t ≤ (28213/2048) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4884261607809092151/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9777880702581404821/1024000000000000000) := imul_nn (4884261607809092151/512000000000000000) (9777880702581404821/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1707059/524288) (1712077/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3339/1024) (2509/524288) (by norm_num) hx2
  have hc2r : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4961649359/5000000000) := cos_encl2 _ (3339/1024) (isub (-1986957869/2000000000) (-4961649359/5000000000) (imul_py (-124113761/125000000) (-9928987183/10000000000) pt74.1 hd2.1 (by norm_num)) (imul_nx (-1137693/2000000000) (1137693/2000000000) pt74.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1141148441/10000000000) := sin_encl2 _ (3339/1024) (iadd (-309048557/2500000000) (-1141148441/10000000000) (imul_py (-1188678141/10000000000) (-74291533/625000000) pt74.2 hd2.1 (by norm_num)) (imul_nx (-47516087/10000000000) (47516087/10000000000) pt74.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4961649359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1141148441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-16457437/25000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6504528253/10000000000) := imul_px (-16457437/25000000) (-6504528253/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-409562557/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-748000487/10000000000) := imul_px (-409562557/5000000000) (-748000487/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (8542563/25000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3495471747/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-409562557/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-748000487/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7741371492093269777/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30995148500218468787/2048000000000000000) := imul_nn (7741371492093269777/512000000000000000) (30995148500218468787/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2677131/1048576) (2692725/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1311/512) (7797/1048576) (by norm_num) hx3
  have hc3r : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4158922371/5000000000) := cos_encl2 _ (1311/512) (isub (-839970579/1000000000) (-4158922371/5000000000) (imul_py (-835889081/1000000000) (-4179329861/5000000000) pt75.1 hd3.1 (by norm_num)) (imul_px (-2040749/500000000) (2040749/500000000) pt75.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2775569473/5000000000) := sin_encl2 _ (1311/512) (iadd (5426677141/10000000000) (2775569473/5000000000) (imul_nn (548883217/1000000000) (5488983917/10000000000) pt75.2 hd3.1 (by norm_num)) (imul_nx (-62155029/10000000000) (62155029/10000000000) pt75.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4158922371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2775569473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4374953741/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2129290517/5000000000) := imul_px (-4374953741/10000000000) (-2129290517/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2778357263/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1445644449/5000000000) := imul_nn (2778357263/10000000000) (1445644449/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-957928541/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-763109287/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1959232149/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2143288411/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9768523215624737547/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1955576140515028307/102400000000000000) := imul_nn (9768523215624737547/512000000000000000) (1955576140515028307/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (240741/1048576) (259995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (489/2048) (9627/1048576) (by norm_num) hx4
  have hc4r : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2434502759/2500000000) := cos_encl2 _ (489/2048) (isub (9694173967/10000000000) (2434502759/2500000000) (imul_nn (9715887751/10000000000) (2429074313/2500000000) pt76.1 hd4.1 (by norm_num)) (imul_px (-2714223/1250000000) (2714223/1250000000) pt76.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (613569501/2500000000) := sin_encl2 _ (489/2048) (iadd (2275767233/10000000000) (613569501/2500000000) (imul_nn (2364972779/10000000000) (1182536229/5000000000) pt76.2 hd4.1 (by norm_num)) (imul_px (-44602773/5000000000) (44602773/5000000000) pt76.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2434502759/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (613569501/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2082573499/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1068900551/2500000000) := imul_nn (2082573499/5000000000) (1068900551/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (977793991/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (538791567/5000000000) := imul_nn (977793991/10000000000) (538791567/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3207218457/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3512492917/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (146851307/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (644174309/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22681808499920622531/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4540707182352837287/204800000000000000) := imul_nn (22681808499920622531/1024000000000000000) (4540707182352837287/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3460511/1048576) (3483233/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6781/2048) (11361/1048576) (by norm_num) hx5
  have hc5r : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9837939921/10000000000) := cos_encl2 _ (6781/2048) (isub (-493753009/500000000) (-9837939921/10000000000) (imul_py (-394271573/400000000) (-1232026347/1250000000) pt77.1 hd5.1 (by norm_num)) (imul_nx (-3654171/2000000000) (3654171/2000000000) pt77.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1579434343/10000000000) := sin_encl2 _ (6781/2048) (iadd (-448280979/2500000000) (-1579434343/10000000000) (imul_py (-84316431/500000000) (-1686229639/10000000000) pt77.2 hd5.1 (by norm_num)) (imul_nx (-3337353/312500000) (3337353/312500000) pt77.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9837939921/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1579434343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-949437701/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3689513627/10000000000) := imul_px (-949437701/2500000000) (-3689513627/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-5516797/80000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-592333819/10000000000) := imul_px (-5516797/80000000) (-592333819/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-590532347/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-17702071/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (449485303/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1314268863/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25251266199817816253/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10110181981071245057/409600000000000000) := imul_nn (25251266199817816253/1024000000000000000) (10110181981071245057/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3046051/524288) (3058525/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11923/2048) (6237/524288) (by norm_num) hx6
  have hc6r : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9007228159/10000000000) := cos_encl2 _ (11923/2048) (isub (8900669183/10000000000) (9007228159/10000000000) (imul_nn (8953631873/10000000000) (8954265469/10000000000) pt78.1 hd6.1 (by norm_num)) (imul_nx (-5296269/1000000000) (5296269/1000000000) pt78.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4345256593/10000000000) := sin_encl2 _ (11923/2048) (iadd (-2279306947/5000000000) (-4345256593/10000000000) (imul_py (-4452092757/10000000000) (-445177773/1000000000) pt78.2 hd6.1 (by norm_num)) (imul_px (-106521137/10000000000) (106521137/10000000000) pt78.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9007228159/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4345256593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2987009037/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1554297281/5000000000) := imul_nn (2987009037/10000000000) (1554297281/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1573278939/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-729120499/5000000000) := imul_px (-1573278939/10000000000) (-729120499/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (239647669/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (732893463/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (84268447/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (146287091/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27423711730623363247/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13724990758830670863/512000000000000000) := imul_nn (27423711730623363247/1024000000000000000) (13724990758830670863/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (54009/32768) (54855/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1701/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-386749263/5000000000) := cos_encl2 _ (1701/1024) (isub (-515349833/5000000000) (-386749263/5000000000) (imul_py (-22553417/250000000) (-112757689/1250000000) pt79.1 hd7.1 (by norm_num)) (imul_px (-64281493/5000000000) (64281493/5000000000) pt79.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9970869963/10000000000) := sin_encl2 _ (1701/1024) (iadd (4973374453/5000000000) (9970869963/10000000000) (imul_nn (9958394531/10000000000) (4979612169/5000000000) pt79.2 hd7.1 (by norm_num)) (imul_nx (-18633/16000000) (18633/16000000) pt79.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-386749263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9970869963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-324605149/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-236307603/10000000000) := imul_px (-324605149/10000000000) (-236307603/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3038780709/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1570096429/5000000000) := imul_nn (3038780709/10000000000) (1570096429/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2071871541/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2695266249/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (742585657/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2155244793/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29305569646880751793/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58667284215438350851/2048000000000000000) := imul_nn (29305569646880751793/1024000000000000000) (58667284215438350851/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1827471/524288) (1842033/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7167/2048) (7281/524288) (by norm_num) hx8
  have hc8r : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9316724191/10000000000) := cos_encl2 _ (7167/2048) (isub (-9414929749/10000000000) (-9316724191/10000000000) (imul_py (-4683139283/5000000000) (-4682687687/5000000000) pt80.1 hd8.1 (by norm_num)) (imul_nx (-48651183/10000000000) (48651183/10000000000) pt80.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-843212047/2500000000) := sin_encl2 _ (7167/2048) (iadd (-29066661/80000000) (-843212047/2500000000) (imul_py (-3503259317/10000000000) (-437865187/1250000000) pt80.2 hd8.1 (by norm_num)) (imul_nx (-32518327/2500000000) (32518327/2500000000) pt80.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9316724191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-843212047/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1369549083/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-131193581/500000000) := imul_px (-1369549083/5000000000) (-131193581/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-132131293/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-949896171/10000000000) := imul_px (-132131293/1250000000) (-949896171/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-5337813/80000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (71394629/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2655877941/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (672118683/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7741371492096539353/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61990297000411912643/2048000000000000000) := imul_nn (7741371492096539353/256000000000000000) (61990297000411912643/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5355065/1048576) (5385671/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10489/2048) (15303/1048576) (by norm_num) hx9
  have hc9r : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2056291757/5000000000) := cos_encl2 _ (10489/2048) (isub (76887507/200000000) (2056291757/5000000000) (imul_nn (3978267579/10000000000) (795738257/2000000000) pt81.1 hd9.1 (by norm_num)) (imul_nx (-133892229/10000000000) (133892229/10000000000) pt81.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9115379467/10000000000) := sin_encl2 _ (10489/2048) (iadd (-9232487149/10000000000) (-9115379467/10000000000) (imul_py (-9174421817/10000000000) (-9173444799/10000000000) pt81.2 hd9.1 (by norm_num)) (imul_px (-14516333/2500000000) (14516333/2500000000) pt81.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2056291757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9115379467/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (125963311/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1115664069/10000000000) := imul_nn (125963311/1250000000) (1115664069/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2504594531/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-477873579/2000000000) := imul_px (-2504594531/10000000000) (-477873579/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (340479863/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (593529349/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (15128341/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (12140319/125000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3245033171555189923/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32481416614333092897/1024000000000000000) := imul_nn (3245033171555189923/102400000000000000) (32481416614333092897/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (287149/1048576) (319059/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (37/128) (15955/1048576) (by norm_num) hx10
  have hc10r : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925697753/2000000000) := cos_encl2 _ (37/128) (isub (9540632339/10000000000) (1925697753/2000000000) (imul_nn (4792002879/5000000000) (4792557673/5000000000) pt82.1 hd10.1 (by norm_num)) (imul_px (-43373419/10000000000) (43373419/10000000000) pt82.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (599276673/2000000000) := sin_encl2 _ (37/128) (iadd (2704361571/10000000000) (599276673/2000000000) (imul_nn (712551869/2500000000) (142526873/500000000) pt82.2 hd10.1 (by norm_num)) (imul_px (-29169181/2000000000) (29169181/2000000000) pt82.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925697753/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (599276673/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (46906381/200000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1226813049/5000000000) := imul_nn (46906381/200000000) (1226813049/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (664797729/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (381783923/5000000000) := imul_nn (664797729/10000000000) (381783923/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2685798913/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (910171199/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (816081139/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (867396683/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16896769039767118681/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67651819331485607019/2048000000000000000) := imul_nn (16896769039767118681/512000000000000000) (67651819331485607019/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (12989/8192) (13251/8192) hx11r (by norm_num)
  have hd11 := dtrig _ (205/128) (131/8192) (by norm_num) hx11
  have hc11r : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18467179/1250000000) := cos_encl2 _ (205/128) (isub (-467449631/10000000000) (-18467179/1250000000) (imul_py (-153806599/5000000000) (-61514773/2000000000) pt83.1 hd11.1 (by norm_num)) (imul_px (-159836433/10000000000) (159836433/10000000000) pt83.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000037339/2000000000) := sin_encl2 _ (205/128) (iadd (1248633811/1250000000) (2000037339/2000000000) (imul_nn (2498497399/2500000000) (9995267587/10000000000) pt83.2 hd11.1 (by norm_num)) (imul_nx (-1229777/2500000000) (1229777/2500000000) pt83.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-18467179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000037339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-112566257/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-34268223/10000000000) := imul_px (-112566257/10000000000) (-34268223/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2317000473/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (150508673/625000000) := imul_nn (2317000473/10000000000) (150508673/625000000) hp11 hs11 (by norm_num)
  have hS11 : (160827041/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3606416573/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (783270403/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2071466067/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35019789415449078859/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70106671310494038209/2048000000000000000) := imul_nn (35019789415449078859/1024000000000000000) (70106671310494038209/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (729489/262144) (738159/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5733/2048) (4335/262144) (by norm_num) hx12
  have hc12r : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4681570359/5000000000) := cos_encl2 _ (5733/2048) (isub (-592214611/625000000) (-4681570359/5000000000) (imul_py (-588745703/625000000) (-4709321623/5000000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-867227/156250000) (867227/156250000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3512096389/10000000000) := sin_encl2 _ (5733/2048) (iadd (3200088079/10000000000) (3512096389/10000000000) (imul_nn (419482847/1250000000) (839080423/2500000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-155774697/10000000000) (155774697/10000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4681570359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3512096389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-541720891/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2059658503/10000000000) := imul_px (-541720891/2500000000) (-2059658503/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (70393993/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (12549399/156250000) := imul_nn (70393993/1000000000) (12549399/156250000) hp12 hs12 (by norm_num)
  have hS12 : (101587273/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (154675807/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1918510771/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (494609367/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36147831294692221707/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7236491622208753759/204800000000000000) := imul_nn (36147831294692221707/1024000000000000000) (7236491622208753759/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2036451/524288) (2054429/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (3995/1024) (8989/524288) (by norm_num) hx13
  have hc13r : (-921000231/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7130758987/10000000000) := cos_encl2 _ (3995/1024) (isub (-921000231/1250000000) (-7130758987/10000000000) (imul_py (-906239151/1250000000) (-7248847627/10000000000) pt85.1 hd13.1 (by norm_num)) (imul_nx (-369027/31250000) (369027/31250000) pt85.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7011880917/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6762266791/10000000000) := sin_encl2 _ (3995/1024) (iadd (-7011880917/10000000000) (-6762266791/10000000000) (imul_py (-6887580017/10000000000) (-6886567691/10000000000) pt85.2 hd13.1 (by norm_num)) (imul_nx (-1243009/100000000) (1243009/100000000) pt85.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-921000231/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7130758987/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7011880917/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6762266791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1606742143/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-746958107/5000000000) := imul_px (-1606742143/10000000000) (-746958107/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-382270689/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1416715951/10000000000) := imul_px (-382270689/2500000000) (-1416715951/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1200393051/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (412827/78125000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1153969393/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3529377719/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-5366751/2500000000) (487659677/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (31763458311/10000000000) (6077535009/1250000000) hT hI13 (by norm_num)
  have e3 := icmul (-20887647859/10000000000) (-9710455391/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (1356792931/1250000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (29687028967/10000000000) := iadd (1356792931/1250000000) (29687028967/10000000000) (iadd (31741991307/10000000000) (49107939749/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-16536469311/10000000000) (72794301/1000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-1433809699/10000000000) (-225384647/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (-4969518957/2500000000) (-18417307363/10000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (8694927/31250000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (22039828537/10000000000) := isub (8694927/31250000) (22039828537/10000000000) (isub (-15634930723/10000000000) (2161752709/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (583561021/10000000000) (163184749/2500000000) hM hr13 (by norm_num)
  have u2 := imul_px (-4212891777/2000000000) (-19497829977/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-2560112233/1250000000) (-18845090981/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-5533571299/2500000000) (-822412547/400000000) hT hr13 (by norm_num)
  have v2 := imul_nx (138351167/2500000000) (62118987/1000000000) hM hi13 (by norm_num)
  have hYI := isub (-11377737533/5000000000) (-21113718343/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-380044796467/2000000000) (-237054644823/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (2580505371/1000000000) (7533683777/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (70827955501/2500000000) (76329248839/2500000000) hw hr13 (by norm_num)
  have g2 := imul_px (-2303925191/5000000000) (-45698039/125000000) hwi hi13 (by norm_num)
  have hZ := iadd (139351985811/5000000000) (75415288059/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4841874887/10000000000) (-1927529407/5000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (268671277263/10000000000) (290559972393/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-3692523091/125000000) (-272526336077/10000000000) g3 g4 (by norm_num)
  have hPR2 : (11031726429/5000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (20930601617/5000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (457825369/400000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (15835301189/5000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11031726429/5000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (457825369/400000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (19/32) (39/64) (28213/2048) (914653/4194304) (11031726429/5000000000) (457825369/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (19/32) ≤ σ) (h2 : σ ≤ (39/64)) (h3 : (28213/2048) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28213/2048) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-13/32) ≤ σ - 1 ∧ σ - 1 ≤ (-25/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10997137/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11116893/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9777880702555730991/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (9777880702555730991/1024000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (427999/131072) (429217/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6697/2048) (609/131072) (by norm_num) hx2
  have hc2r : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911588207/10000000000) := cos_encl2 _ (6697/2048) (isub (-4961798341/5000000000) (-9911588207/10000000000) (imul_py (-9917645971/10000000000) (-4958769459/5000000000) pt86.1 hd2.1 (by norm_num)) (imul_nx (-5950711/10000000000) (5950711/10000000000) pt86.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1234647149/10000000000) := sin_encl2 _ (6697/2048) (iadd (-1326821719/10000000000) (-1234647149/10000000000) (imul_py (-1280741347/10000000000) (-1280727521/10000000000) pt86.2 hd2.1 (by norm_num)) (imul_nx (-11520093/2500000000) (11520093/2500000000) pt86.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9911588207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1234647149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3287779167/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3248426121/5000000000) := imul_px (-3287779167/5000000000) (-3248426121/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-439588281/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-809287061/10000000000) := imul_px (-439588281/5000000000) (-809287061/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1712220833/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1751573879/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-439588281/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-809287061/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8589621/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8738347/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15497574250083546457/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (15497574250083546457/1024000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (336583/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2637/1024) (953/131072) (by norm_num) hx3
  have hc3r : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4199579137/5000000000) := cos_encl2 _ (2637/1024) (isub (-847741103/1000000000) (-4199579137/5000000000) (imul_py (-527399761/625000000) (-1054771641/1250000000) pt87.1 hd3.1 (by norm_num)) (imul_px (-19507427/5000000000) (19507427/5000000000) pt87.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2713654357/5000000000) := sin_encl2 _ (2637/1024) (iadd (1326114719/2500000000) (2713654357/5000000000) (imul_nn (5365812877/10000000000) (5365954713/10000000000) pt87.2 hd3.1 (by norm_num)) (imul_nx (-61354001/10000000000) (61354001/10000000000) pt87.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4199579137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2713654357/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-441542621/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4300212043/10000000000) := imul_px (-441542621/1000000000) (-4300212043/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (678945949/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2826792409/10000000000) := imul_nn (678945949/2500000000) (2826792409/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-30968267/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-159412857/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (918303617/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (504376337/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7208409/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3683129/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19555761405124581027/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (19555761405124581027/1024000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (64887/262144) (69769/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (263/1024) (2441/262144) (by norm_num) hx4
  have hc4r : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (605977453/625000000) := cos_encl2 _ (263/1024) (isub (9647912603/10000000000) (605977453/625000000) (imul_nn (9671566267/10000000000) (604499099/625000000) pt88.1 hd4.1 (by norm_num)) (imul_px (-739177/312500000) (739177/312500000) pt88.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (657569479/2500000000) := sin_encl2 _ (263/1024) (iadd (2450042993/10000000000) (657569479/2500000000) (imul_nn (254010539/1000000000) (2540215519/10000000000) pt88.2 hd4.1 (by norm_num)) (imul_px (-90062397/10000000000) (90062397/10000000000) pt88.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (605977453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (657569479/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1036317647/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (532124789/1250000000) := imul_nn (1036317647/2500000000) (532124789/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (1052672383/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1154858217/10000000000) := imul_nn (1052672383/10000000000) (1154858217/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (788571511/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3459934027/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2889279617/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (634472713/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (786493/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3226091/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45407071823476940571/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (45407071823476940571/2048000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1741613/524288) (1752787/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6825/2048) (5587/524288) (by norm_num) hx5
  have hc5r : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898753853/5000000000) := cos_encl2 _ (6825/2048) (isub (-4919255053/5000000000) (-4898753853/5000000000) (imul_py (-9818287643/10000000000) (-9817730169/10000000000) pt89.1 hd5.1 (by norm_num)) (imul_nx (-20222463/10000000000) (20222463/10000000000) pt89.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1792955189/10000000000) := sin_encl2 _ (6825/2048) (iadd (-2002317293/10000000000) (-1792955189/10000000000) (imul_py (-474422529/2500000000) (-948791183/5000000000) pt89.2 hd5.1 (by norm_num)) (imul_nx (-104627177/10000000000) (104627177/10000000000) pt89.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4898753853/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1792955189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-472961797/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-367435037/1000000000) := imul_px (-472961797/1250000000) (-367435037/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-770051217/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-672410347/10000000000) := imul_px (-770051217/10000000000) (-672410347/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-157352083/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-214416343/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5298071/25000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1249976609/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5630329/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2895095/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50550909905304764773/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (50550909905304764773/2048000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (382291/65536) (383853/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (11971/2048) (781/65536) (by norm_num) hx6
  have hc6r : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1821336671/2000000000) := cos_encl2 _ (11971/2048) (isub (225123969/250000000) (1821336671/2000000000) (imul_nn (2263874881/2500000000) (9056142591/10000000000) pt90.1 hd6.1 (by norm_num)) (imul_nx (-12635191/2500000000) (12635191/2500000000) pt90.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1033199847/2500000000) := sin_encl2 _ (11971/2048) (iadd (-543618339/1250000000) (-1033199847/2500000000) (imul_py (-2120511813/5000000000) (-2120361237/5000000000) pt90.2 hd6.1 (by norm_num)) (imul_px (-53961543/5000000000) (53961543/5000000000) pt90.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1821336671/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1033199847/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3022007969/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (78572969/250000000) := imul_nn (3022007969/10000000000) (78572969/250000000) hp6 hc6 (by norm_num)
  have hi6 : (-187614767/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-693470843/5000000000) := imul_px (-187614767/1250000000) (-693470843/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2392599637/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2928502417/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (77288783/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (278252883/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2562761/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5283761/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (54899963035271194727/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (54899963035271194727/2048000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (877399/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1727/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1025286017/10000000000) := cos_encl2 _ (1727/1024) (isub (-256799093/2000000000) (-1025286017/10000000000) (imul_py (-57734483/500000000) (-577295911/5000000000) pt91.1 hd7.1 (by norm_num)) (imul_px (-25861161/2000000000) (25861161/2000000000) pt91.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9948142233/10000000000) := sin_encl2 _ (1727/1024) (iadd (99172379/100000000) (9948142233/10000000000) (imul_nn (9932269251/10000000000) (4966555441/5000000000) pt91.2 hd7.1 (by norm_num)) (imul_nx (-15031351/10000000000) (15031351/10000000000) pt91.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1025286017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9948142233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-101094323/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1957687/62500000) := imul_px (-101094323/2500000000) (-1957687/62500000) hp7 hc7 (by norm_num)
  have hi7 : (378720619/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3133035061/10000000000) := imul_nn (378720619/1250000000) (3133035061/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (397644469/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2615272497/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (228004701/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4246046593/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (1181243/4194304) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2440509/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58667284215386833913/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (58667284215386833913/2048000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3684057/1048576) (3713319/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (903/256) (14631/1048576) (by norm_num) hx8
  have hc8r : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9211759307/10000000000) := cos_encl2 _ (903/256) (isub (-9317660569/10000000000) (-9211759307/10000000000) (imul_py (-4632580451/5000000000) (-4632129487/5000000000) pt92.1 hd8.1 (by norm_num)) (imul_nx (-52499667/10000000000) (52499667/10000000000) pt92.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3632906461/10000000000) := sin_encl2 _ (903/256) (iadd (-486478773/1250000000) (-3632906461/10000000000) (imul_py (-1881275729/5000000000) (-3762185187/10000000000) pt92.2 hd8.1 (by norm_num)) (imul_nx (-64639363/5000000000) (64639363/5000000000) pt92.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9211759307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3632906461/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2710799513/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2594310331/10000000000) := imul_px (-2710799513/10000000000) (-2594310331/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1132255387/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-204627291/2000000000) := imul_px (-1132255387/10000000000) (-204627291/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-45161073/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (10481083/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2515819829/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1611455069/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2198863/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4551333/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15497574250090091873/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (15497574250090091873/512000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5385329/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2637/512) (15247/1048576) (by norm_num) hx9
  have hc9r : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1093246621/2500000000) := cos_encl2 _ (2637/512) (isub (64205893/156250000) (1093246621/2500000000) (imul_nn (4240857631/10000000000) (848261201/2000000000) pt93.1 hd9.1 (by norm_num)) (imul_nx (-131680479/10000000000) (131680479/10000000000) pt93.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4496690771/5000000000) := sin_encl2 _ (2637/512) (iadd (-9117681787/10000000000) (-4496690771/5000000000) (imul_py (-4528005173/5000000000) (-9055052983/10000000000) pt93.2 hd9.1 (by norm_num)) (imul_px (-61671441/10000000000) (61671441/10000000000) pt93.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1093246621/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4496690771/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1077117633/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (59315317/500000000) := imul_nn (1077117633/10000000000) (59315317/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-494690013/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2357389201/10000000000) := imul_px (-494690013/2000000000) (-2357389201/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (70908093/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (603634253/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (10592441/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (865520937/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4124247/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4275335/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6496283322861461243/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (6496283322861461243/204800000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159437/524288) (175411/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (327/1024) (7987/524288) (by norm_num) hx10
  have hc10r : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9542266019/10000000000) := cos_encl2 _ (327/1024) (isub (2361378571/2500000000) (9542266019/10000000000) (imul_nn (296666853/312500000) (9494441007/10000000000) pt94.1 hd10.1 (by norm_num)) (imul_px (-11956253/2500000000) (11956253/2500000000) pt94.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65679993/200000000) := sin_encl2 _ (327/1024) (iadd (149717943/500000000) (65679993/200000000) (imul_nn (3138997113/10000000000) (3139361397/10000000000) pt94.2 hd10.1 (by norm_num)) (imul_px (-144638253/10000000000) (144638253/10000000000) pt94.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9542266019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (65679993/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2321936723/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (243165397/1000000000) := imul_nn (2321936723/10000000000) (243165397/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (736086103/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (836861053/10000000000) := imul_nn (736086103/10000000000) (836861053/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (669119297/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (909730619/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (778455867/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (170238199/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (3891535/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4040111/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33825909665717002721/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (846457031298139839/25600000000000000) := imul_nn (33825909665717002721/1024000000000000000) (846457031298139839/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1695355/1048576) (1728901/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (209/128) (16773/1048576) (by norm_num) hx11
  have hc11r : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92006541/2000000000) := cos_encl2 _ (209/128) (isub (-389708287/5000000000) (-92006541/2000000000) (imul_py (-123952857/2000000000) (-309842497/5000000000) pt95.1 hd11.1 (by norm_num)) (imul_px (-159652289/10000000000) (159652289/10000000000) pt95.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990689871/10000000000) := sin_encl2 _ (209/128) (iadd (4984792749/5000000000) (9990689871/10000000000) (imul_nn (1995899847/2000000000) (4990388067/5000000000) pt95.2 hd11.1 (by norm_num)) (imul_nx (-9913737/10000000000) (9913737/10000000000) pt95.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-92006541/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9990689871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-187690823/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-6669139/625000000) := imul_px (-187690823/10000000000) (-6669139/625000000) hp11 hc11 (by norm_num)
  have hi11 : (2312480861/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (601462961/2500000000) := imul_nn (2312480861/10000000000) (601462961/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (497757273/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (883054063/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (386367091/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2054116917/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3690571/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3836687/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70106671310442408419/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (877172047375479229/25600000000000000) := imul_nn (70106671310442408419/2048000000000000000) (877172047375479229/25600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (738053/262144) (746747/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (725/256) (4347/262144) (by norm_num) hx12
  have hc12r : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9472846169/10000000000) := cos_encl2 _ (725/256) (isub (-9575189807/10000000000) (-9472846169/10000000000) (imul_py (-238116819/250000000) (-595210201/625000000) pt96.1 hd12.1 (by norm_num)) (imul_px (-50517047/10000000000) (50517047/10000000000) pt96.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3204351953/10000000000) := sin_encl2 _ (725/256) (iadd (1444023769/5000000000) (3204351953/10000000000) (imul_nn (38074879/125000000) (3046409171/10000000000) pt96.2 hd12.1 (by norm_num)) (imul_nx (-78971391/5000000000) (78971391/5000000000) pt96.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9472846169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3204351953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-136856013/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2083790979/10000000000) := imul_px (-136856013/625000000) (-2083790979/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (317649379/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (146557039/2000000000) := imul_nn (317649379/5000000000) (146557039/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (299090157/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1448425273/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1863117743/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4841019029/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3514879/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (914653/4194304) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72364916222035879587/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (90542712318423779/2560000000000000) := imul_nn (72364916222035879587/2048000000000000000) (90542712318423779/2560000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2054423/524288) (2072297/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2015/512) (8937/524288) (by norm_num) hx13
  have hc13r : (-1782967343/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1721932669/2500000000) := cos_encl2 _ (2015/512) (isub (-1782967343/2500000000) (-1721932669/2500000000) (imul_py (-7010309263/10000000000) (-1401858157/2000000000) pt97.1 hd13.1 (by norm_num)) (imul_nx (-121560109/10000000000) (121560109/10000000000) pt97.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-3625403137/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7010775107/10000000000) := sin_encl2 _ (2015/512) (iadd (-3625403137/5000000000) (-7010775107/10000000000) (imul_py (-7131308719/10000000000) (-3565136331/5000000000) pt97.2 hd13.1 (by norm_num)) (imul_nx (-23899511/2000000000) (23899511/2000000000) pt97.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1782967343/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1721932669/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-3625403137/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7010775107/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-155524867/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-721500513/5000000000) := imul_px (-155524867/1000000000) (-721500513/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-197648159/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-734389609/5000000000) := imul_px (-197648159/1250000000) (-734389609/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1256158513/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (5424247/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1072525107/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3372239811/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-2203601/10000000000) (127578599/2500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (5909990399/2000000000) (46500025519/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-2021823271/1000000000) (-9379506669/5000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (2332378921/2500000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (28251326577/10000000000) := iadd (2332378921/2500000000) (28251326577/10000000000) (iadd (14773874197/5000000000) (9402067983/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8660624123/5000000000) (74795281/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-171246553/1250000000) (-837910239/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-2569426067/1250000000) (-9547064917/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (2610791827/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (22000176241/10000000000) := isub (2610791827/10000000000) (22000176241/10000000000) (isub (-16483338007/10000000000) (288953541/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (19/32) ≤ σ ∧ σ ≤ (39/64) := ⟨h1, h2⟩
  have h2s : (3/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (22546891/400000000) (631819773/10000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-1090153127/500000000) (-20233724647/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-4247878053/2000000000) (-9800952437/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10722710557/5000000000) (-3975721479/2000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (286870941/5000000000) (642356517/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-22087777631/10000000000) (-20452349277/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1237792969/5000000000) (-2319335937/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-475964508057/2500000000) (-1900067732333/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (25829772949/10000000000) (30163574219/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (137089984361/5000000000) (1184389069/40000000) hw hr13 (by norm_num)
  have g2 := imul_px (-4769419931/10000000000) (-3793823371/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (269410548791/10000000000) (292303443879/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4691185869/10000000000) (-1863619443/5000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (69769499951/2500000000) (150517614027/5000000000) hw hi13 (by norm_num)
  have hZI := isub (-305726413923/10000000000) (-28280523869/1000000000) g3 g4 (by norm_num)
  have hPR2 : (10428729409/5000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (8148952347/2000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (33991193/31250000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (31231210963/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10428729409/5000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (33991193/31250000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (19/32) (39/64) (1765/128) (914653/4194304) (10428729409/5000000000) (33991193/31250000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (14093/1024) ≤ t) (h4 : t ≤ (28213/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14093/1024) ≤ t ∧ t ≤ (28213/2048) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2r : (4884261607809092151/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9777880702581404821/1024000000000000000) := imul_nn (4884261607809092151/512000000000000000) (9777880702581404821/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1707059/524288) (1712077/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3339/1024) (2509/524288) (by norm_num) hx2
  have hc2r : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4961649359/5000000000) := cos_encl2 _ (3339/1024) (isub (-1986957869/2000000000) (-4961649359/5000000000) (imul_py (-124113761/125000000) (-9928987183/10000000000) pt74.1 hd2.1 (by norm_num)) (imul_nx (-1137693/2000000000) (1137693/2000000000) pt74.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1141148441/10000000000) := sin_encl2 _ (3339/1024) (iadd (-309048557/2500000000) (-1141148441/10000000000) (imul_py (-1188678141/10000000000) (-74291533/625000000) pt74.2 hd2.1 (by norm_num)) (imul_nx (-47516087/10000000000) (47516087/10000000000) pt74.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1986957869/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4961649359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-309048557/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1141148441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-814007887/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-643446157/1000000000) := imul_px (-814007887/1250000000) (-643446157/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-810301511/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-184985759/2500000000) := imul_px (-810301511/10000000000) (-184985759/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (435992113/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (356553843/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-810301511/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-184985759/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp50 rp51 h1 h2
  have hx3r : (7741371492093269777/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (30995148500218468787/2048000000000000000) := imul_nn (7741371492093269777/512000000000000000) (30995148500218468787/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2677131/1048576) (2692725/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1311/512) (7797/1048576) (by norm_num) hx3
  have hc3r : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4158922371/5000000000) := cos_encl2 _ (1311/512) (isub (-839970579/1000000000) (-4158922371/5000000000) (imul_py (-835889081/1000000000) (-4179329861/5000000000) pt75.1 hd3.1 (by norm_num)) (imul_px (-2040749/500000000) (2040749/500000000) pt75.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2775569473/5000000000) := sin_encl2 _ (1311/512) (iadd (5426677141/10000000000) (2775569473/5000000000) (imul_nn (548883217/1000000000) (5488983917/10000000000) pt75.2 hd3.1 (by norm_num)) (imul_nx (-62155029/10000000000) (62155029/10000000000) pt75.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-839970579/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4158922371/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5426677141/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2775569473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-860098973/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4186102637/10000000000) := imul_px (-860098973/2000000000) (-4186102637/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (341383919/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (710520259/2500000000) := imul_nn (341383919/1250000000) (710520259/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-812557961/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-620564207/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1920769841/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1051069/5000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4r : (9768523215624737547/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1955576140515028307/102400000000000000) := imul_nn (9768523215624737547/512000000000000000) (1955576140515028307/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (240741/1048576) (259995/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (489/2048) (9627/1048576) (by norm_num) hx4
  have hc4r : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2434502759/2500000000) := cos_encl2 _ (489/2048) (isub (9694173967/10000000000) (2434502759/2500000000) (imul_nn (9715887751/10000000000) (2429074313/2500000000) pt76.1 hd4.1 (by norm_num)) (imul_px (-2714223/1250000000) (2714223/1250000000) pt76.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (613569501/2500000000) := sin_encl2 _ (489/2048) (iadd (2275767233/10000000000) (613569501/2500000000) (imul_nn (2364972779/10000000000) (1182536229/5000000000) pt76.2 hd4.1 (by norm_num)) (imul_px (-44602773/5000000000) (44602773/5000000000) pt76.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9694173967/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2434502759/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2275767233/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (613569501/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1018974171/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2091992351/5000000000) := imul_nn (1018974171/2500000000) (2091992351/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (956841929/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (263623177/2500000000) := imul_nn (956841929/10000000000) (263623177/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3263338723/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (712684099/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (287761177/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (789157677/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp54 rp55 h1 h2
  have hx5r : (22681808499920622531/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4540707182352837287/204800000000000000) := imul_nn (22681808499920622531/1024000000000000000) (4540707182352837287/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3460511/1048576) (3483233/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6781/2048) (11361/1048576) (by norm_num) hx5
  have hc5r : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9837939921/10000000000) := cos_encl2 _ (6781/2048) (isub (-493753009/500000000) (-9837939921/10000000000) (imul_py (-394271573/400000000) (-1232026347/1250000000) pt77.1 hd5.1 (by norm_num)) (imul_nx (-3654171/2000000000) (3654171/2000000000) pt77.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1579434343/10000000000) := sin_encl2 _ (6781/2048) (iadd (-448280979/2500000000) (-1579434343/10000000000) (imul_py (-84316431/500000000) (-1686229639/10000000000) pt77.2 hd5.1 (by norm_num)) (imul_nx (-3337353/312500000) (3337353/312500000) pt77.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-493753009/500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9837939921/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-448280979/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1579434343/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-925859437/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-224868057/625000000) := imul_px (-925859437/2500000000) (-224868057/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-8405927/125000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-144405977/2500000000) := imul_px (-8405927/125000000) (-144405977/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-17603961/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-34468417/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (220513761/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6447517/25000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (25251266199817816253/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10110181981071245057/409600000000000000) := imul_nn (25251266199817816253/1024000000000000000) (10110181981071245057/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3046051/524288) (3058525/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11923/2048) (6237/524288) (by norm_num) hx6
  have hc6r : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9007228159/10000000000) := cos_encl2 _ (11923/2048) (isub (8900669183/10000000000) (9007228159/10000000000) (imul_nn (8953631873/10000000000) (8954265469/10000000000) pt78.1 hd6.1 (by norm_num)) (imul_nx (-5296269/1000000000) (5296269/1000000000) pt78.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4345256593/10000000000) := sin_encl2 _ (11923/2048) (iadd (-2279306947/5000000000) (-4345256593/10000000000) (imul_py (-4452092757/10000000000) (-445177773/1000000000) pt78.2 hd6.1 (by norm_num)) (imul_px (-106521137/10000000000) (106521137/10000000000) pt78.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8900669183/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9007228159/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2279306947/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4345256593/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2904543757/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (12091089/40000000) := imul_nn (2904543757/10000000000) (12091089/40000000) hp6 hc6 (by norm_num)
  have hi6 : (-191230467/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-177247739/1250000000) := imul_px (-191230467/1250000000) (-177247739/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (616111183/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2988303833/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (337646937/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (145128111/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (27423711730623363247/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13724990758830670863/512000000000000000) := imul_nn (27423711730623363247/1024000000000000000) (13724990758830670863/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (54009/32768) (54855/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (1701/1024) (423/32768) (by norm_num) hx7
  have hc7r : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-386749263/5000000000) := cos_encl2 _ (1701/1024) (isub (-515349833/5000000000) (-386749263/5000000000) (imul_py (-22553417/250000000) (-112757689/1250000000) pt79.1 hd7.1 (by norm_num)) (imul_px (-64281493/5000000000) (64281493/5000000000) pt79.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9970869963/10000000000) := sin_encl2 _ (1701/1024) (iadd (4973374453/5000000000) (9970869963/10000000000) (imul_nn (9958394531/10000000000) (4979612169/5000000000) pt79.2 hd7.1 (by norm_num)) (imul_nx (-18633/16000000) (18633/16000000) pt79.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-515349833/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-386749263/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4973374453/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9970869963/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-2519073/80000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-28653851/1250000000) := imul_px (-2519073/80000000) (-28653851/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1473888581/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3046152783/10000000000) := imul_nn (1473888581/5000000000) (3046152783/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2149560607/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (110362921/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (905767759/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4207177671/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp60 rp61 h1 h2
  have hx8r : (29305569646880751793/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58667284215438350851/2048000000000000000) := imul_nn (29305569646880751793/1024000000000000000) (58667284215438350851/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1827471/524288) (1842033/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7167/2048) (7281/524288) (by norm_num) hx8
  have hc8r : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9316724191/10000000000) := cos_encl2 _ (7167/2048) (isub (-9414929749/10000000000) (-9316724191/10000000000) (imul_py (-4683139283/5000000000) (-4682687687/5000000000) pt80.1 hd8.1 (by norm_num)) (imul_nx (-48651183/10000000000) (48651183/10000000000) pt80.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-843212047/2500000000) := sin_encl2 _ (7167/2048) (iadd (-29066661/80000000) (-843212047/2500000000) (imul_py (-3503259317/10000000000) (-437865187/1250000000) pt80.2 hd8.1 (by norm_num)) (imul_nx (-32518327/2500000000) (32518327/2500000000) pt80.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9414929749/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9316724191/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-29066661/80000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-843212047/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-530306417/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2539988307/10000000000) := imul_px (-530306417/2000000000) (-2539988307/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1023257559/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-183905733/2000000000) := imul_px (-1023257559/10000000000) (-183905733/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-250985739/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (109542359/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2599813477/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1643824503/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp62 rp63 h1 h2
  have hx9r : (7741371492096539353/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (61990297000411912643/2048000000000000000) := imul_nn (7741371492096539353/256000000000000000) (61990297000411912643/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5355065/1048576) (5385671/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10489/2048) (15303/1048576) (by norm_num) hx9
  have hc9r : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2056291757/5000000000) := cos_encl2 _ (10489/2048) (isub (76887507/200000000) (2056291757/5000000000) (imul_nn (3978267579/10000000000) (795738257/2000000000) pt81.1 hd9.1 (by norm_num)) (imul_nx (-133892229/10000000000) (133892229/10000000000) pt81.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9115379467/10000000000) := sin_encl2 _ (10489/2048) (iadd (-9232487149/10000000000) (-9115379467/10000000000) (imul_py (-9174421817/10000000000) (-9173444799/10000000000) pt81.2 hd9.1 (by norm_num)) (imul_px (-14516333/2500000000) (14516333/2500000000) pt81.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (76887507/200000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2056291757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9232487149/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9115379467/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (973697369/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (134751469/1250000000) := imul_nn (973697369/10000000000) (134751469/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1210033743/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2308729039/10000000000) := imul_px (-1210033743/5000000000) (-2308729039/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (471725891/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (129709647/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (179745991/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (978919967/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (3245033171555189923/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32481416614333092897/1024000000000000000) := imul_nn (3245033171555189923/102400000000000000) (32481416614333092897/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (287149/1048576) (319059/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (37/128) (15955/1048576) (by norm_num) hx10
  have hc10r : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925697753/2000000000) := cos_encl2 _ (37/128) (isub (9540632339/10000000000) (1925697753/2000000000) (imul_nn (4792002879/5000000000) (4792557673/5000000000) pt82.1 hd10.1 (by norm_num)) (imul_px (-43373419/10000000000) (43373419/10000000000) pt82.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (599276673/2000000000) := sin_encl2 _ (37/128) (iadd (2704361571/10000000000) (599276673/2000000000) (imul_nn (712551869/2500000000) (142526873/500000000) pt82.2 hd10.1 (by norm_num)) (imul_px (-29169181/2000000000) (29169181/2000000000) pt82.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9540632339/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925697753/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2704361571/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (599276673/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (282804853/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2366919163/10000000000) := imul_nn (282804853/1250000000) (2366919163/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (320652363/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (736584669/10000000000) := imul_nn (320652363/5000000000) (736584669/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (546832943/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3664015633/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (821050717/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (428876159/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp66 rp67 h1 h2
  have hx11r : (16896769039767118681/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67651819331485607019/2048000000000000000) := imul_nn (16896769039767118681/512000000000000000) (67651819331485607019/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (12989/8192) (13251/8192) hx11r (by norm_num)
  have hd11 := dtrig _ (205/128) (131/8192) (by norm_num) hx11
  have hc11r : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-18467179/1250000000) := cos_encl2 _ (205/128) (isub (-467449631/10000000000) (-18467179/1250000000) (imul_py (-153806599/5000000000) (-61514773/2000000000) pt83.1 hd11.1 (by norm_num)) (imul_px (-159836433/10000000000) (159836433/10000000000) pt83.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000037339/2000000000) := sin_encl2 _ (205/128) (iadd (1248633811/1250000000) (2000037339/2000000000) (imul_nn (2498497399/2500000000) (9995267587/10000000000) pt83.2 hd11.1 (by norm_num)) (imul_nx (-1229777/2500000000) (1229777/2500000000) pt83.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-467449631/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-18467179/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1248633811/1250000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2000037339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-54213373/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-16504023/5000000000) := imul_px (-54213373/5000000000) (-16504023/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (2231795281/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1159790949/5000000000) := imul_nn (2231795281/10000000000) (1159790949/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2625737969/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3631007587/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1526422999/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2017543267/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp68 rp69 h1 h2
  have hx12r : (35019789415449078859/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70106671310494038209/2048000000000000000) := imul_nn (35019789415449078859/1024000000000000000) (70106671310494038209/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (729489/262144) (738159/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (5733/2048) (4335/262144) (by norm_num) hx12
  have hc12r : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4681570359/5000000000) := cos_encl2 _ (5733/2048) (isub (-592214611/625000000) (-4681570359/5000000000) (imul_py (-588745703/625000000) (-4709321623/5000000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-867227/156250000) (867227/156250000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3512096389/10000000000) := sin_encl2 _ (5733/2048) (iadd (3200088079/10000000000) (3512096389/10000000000) (imul_nn (419482847/1250000000) (839080423/2500000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-155774697/10000000000) (155774697/10000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-592214611/625000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4681570359/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (3200088079/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3512096389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2084363013/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-396244219/2000000000) := imul_px (-2084363013/10000000000) (-396244219/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (677131979/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (38628753/500000000) := imul_nn (677131979/10000000000) (38628753/500000000) hp12 hs12 (by norm_num)
  have hS12 : (135343739/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (412446623/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3729977977/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2403830797/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-644447849/10000000000) (-25376951/1250000000) hM hS12 (by norm_num)
  have e2 := imul_nn (51334550419/10000000000) (33114881971/5000000000) hT hI12 (by norm_num)
  have e3 := icmul (-6253089039/2500000000) (-1188732657/500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (12838873207/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (21126047597/5000000000) := iadd (12838873207/5000000000) (21126047597/5000000000) (iadd (5069010257/1000000000) (33013374167/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7450778569/10000000000) (4545451787/2000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-1877992811/10000000000) (-1398741741/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (2031395937/2500000000) (115886259/125000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-42138041/1000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (8239833999/5000000000) := isub (-42138041/1000000000) (8239833999/5000000000) (isub (884952031/1000000000) (12302625873/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (74295791/1000000000) (407102151/5000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (9319161113/10000000000) (10642900473/10000000000) hT hi12 (by norm_num)
  have hY := iadd (10062119023/10000000000) (458284191/400000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1794620779/625000000) (-27266942277/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-301787133/10000000000) (-63481123/2500000000) hM hi12 (by norm_num)
  have hYI := isub (-7115001993/2500000000) (-3370644393/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1900189802647/10000000000) (-1896402978897/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7526473999/2500000000) (17219848633/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (375719358641/10000000000) (49508566779/1250000000) hw hr12 (by norm_num)
  have g2 := imul_nn (2038566493/10000000000) (2660725119/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (188878962567/5000000000) (398729259351/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7178483117/10000000000) (-5964643623/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-3670098127/250000000) (-2006429847/156250000) hw hi12 (by norm_num)
  have hZI := isub (121233027091/10000000000) (140839281457/10000000000) g3 g4 (by norm_num)
  have hPR2 : (451450259/200000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (39989988873/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13903093183/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (633754451/200000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (451450259/200000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (13903093183/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (39/64) (5/8) (28213/2048) (230661/1048576) (451450259/200000000) (13903093183/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (39/64) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (28213/2048) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28213/2048) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-25/64) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5498571/8388608) := rpow_mid 2 (by norm_num) rp48 rp49 h1 h2
  have hx2r : (9777880702555730991/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (9777880702555730991/1024000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (427999/131072) (429217/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6697/2048) (609/131072) (by norm_num) hx2
  have hc2r : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9911588207/10000000000) := cos_encl2 _ (6697/2048) (isub (-4961798341/5000000000) (-9911588207/10000000000) (imul_py (-9917645971/10000000000) (-4958769459/5000000000) pt86.1 hd2.1 (by norm_num)) (imul_nx (-5950711/10000000000) (5950711/10000000000) pt86.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1234647149/10000000000) := sin_encl2 _ (6697/2048) (iadd (-1326821719/10000000000) (-1234647149/10000000000) (imul_py (-1280741347/10000000000) (-1280727521/10000000000) pt86.2 hd2.1 (by norm_num)) (imul_nx (-11520093/2500000000) (11520093/2500000000) pt86.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4961798341/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9911588207/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1326821719/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1234647149/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6504726521/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1606717061/2500000000) := imul_px (-6504726521/10000000000) (-1606717061/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-434853043/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-800569433/10000000000) := imul_px (-434853043/5000000000) (-800569433/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3495273479/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (893282939/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-434853043/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-800569433/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4294813/8388608) := rpow_mid 3 (by norm_num) rp50 rp51 h1 h2
  have hx3r : (15497574250083546457/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (15497574250083546457/1024000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (336583/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2637/1024) (953/131072) (by norm_num) hx3
  have hc3r : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4199579137/5000000000) := cos_encl2 _ (2637/1024) (isub (-847741103/1000000000) (-4199579137/5000000000) (imul_py (-527399761/625000000) (-1054771641/1250000000) pt87.1 hd3.1 (by norm_num)) (imul_px (-19507427/5000000000) (19507427/5000000000) pt87.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2713654357/5000000000) := sin_encl2 _ (2637/1024) (iadd (1326114719/2500000000) (2713654357/5000000000) (imul_nn (5365812877/10000000000) (5365954713/10000000000) pt87.2 hd3.1 (by norm_num)) (imul_nx (-61354001/10000000000) (61354001/10000000000) pt87.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-847741103/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4199579137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1326114719/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2713654357/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2170139259/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-528378139/1250000000) := imul_px (-2170139259/5000000000) (-528378139/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2669562847/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (555736447/2000000000) := imul_nn (2669562847/10000000000) (555736447/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-845005039/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-163473339/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1799856761/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (989056401/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3604207/8388608) := rpow_mid 4 (by norm_num) rp52 rp53 h1 h2
  have hx4r : (19555761405124581027/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (19555761405124581027/1024000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (64887/262144) (69769/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (263/1024) (2441/262144) (by norm_num) hx4
  have hc4r : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (605977453/625000000) := cos_encl2 _ (263/1024) (isub (9647912603/10000000000) (605977453/625000000) (imul_nn (9671566267/10000000000) (604499099/625000000) pt88.1 hd4.1 (by norm_num)) (imul_px (-739177/312500000) (739177/312500000) pt88.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (657569479/2500000000) := sin_encl2 _ (263/1024) (iadd (2450042993/10000000000) (657569479/2500000000) (imul_nn (254010539/1000000000) (2540215519/10000000000) pt88.2 hd4.1 (by norm_num)) (imul_px (-90062397/10000000000) (90062397/10000000000) pt88.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9647912603/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (605977453/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2450042993/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (657569479/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4056446183/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2082889727/5000000000) := imul_nn (4056446183/10000000000) (2082889727/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (206023167/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (565055971/5000000000) := imul_nn (206023167/2000000000) (565055971/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (401430143/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1755943049/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (707493149/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (388528093/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6291949/16777216) := rpow_mid 5 (by norm_num) rp54 rp55 h1 h2
  have hx5r : (45407071823476940571/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (45407071823476940571/2048000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1741613/524288) (1752787/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6825/2048) (5587/524288) (by norm_num) hx5
  have hc5r : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898753853/5000000000) := cos_encl2 _ (6825/2048) (isub (-4919255053/5000000000) (-4898753853/5000000000) (imul_py (-9818287643/10000000000) (-9817730169/10000000000) pt89.1 hd5.1 (by norm_num)) (imul_nx (-20222463/10000000000) (20222463/10000000000) pt89.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1792955189/10000000000) := sin_encl2 _ (6825/2048) (iadd (-2002317293/10000000000) (-1792955189/10000000000) (imul_py (-474422529/2500000000) (-948791183/5000000000) pt89.2 hd5.1 (by norm_num)) (imul_nx (-104627177/10000000000) (104627177/10000000000) pt89.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4919255053/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4898753853/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2002317293/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1792955189/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-922432599/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3583102217/10000000000) := imul_px (-922432599/2500000000) (-3583102217/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-46932989/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-65571183/1000000000) := imul_px (-46932989/625000000) (-65571183/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-119572313/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-71216119/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (519761193/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1226256457/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2815167/8388608) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (50550909905304764773/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (50550909905304764773/2048000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (382291/65536) (383853/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (11971/2048) (781/65536) (by norm_num) hx6
  have hc6r : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1821336671/2000000000) := cos_encl2 _ (11971/2048) (isub (225123969/250000000) (1821336671/2000000000) (imul_nn (2263874881/2500000000) (9056142591/10000000000) pt90.1 hd6.1 (by norm_num)) (imul_nx (-12635191/2500000000) (12635191/2500000000) pt90.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1033199847/2500000000) := sin_encl2 _ (11971/2048) (iadd (-543618339/1250000000) (-1033199847/2500000000) (imul_py (-2120511813/5000000000) (-2120361237/5000000000) pt90.2 hd6.1 (by norm_num)) (imul_px (-53961543/5000000000) (53961543/5000000000) pt90.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (225123969/250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1821336671/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543618339/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1033199847/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2938576439/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3056148823/10000000000) := imul_nn (2938576439/10000000000) (3056148823/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-364870169/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-134865103/1000000000) := imul_px (-364870169/2500000000) (-134865103/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (2460287187/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (93279147/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (9680689/156250000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (275965471/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5125527/16777216) := rpow_mid 7 (by norm_num) rp58 rp59 h1 h2
  have hx7r : (54899963035271194727/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (54899963035271194727/2048000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (877399/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1727/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1025286017/10000000000) := cos_encl2 _ (1727/1024) (isub (-256799093/2000000000) (-1025286017/10000000000) (imul_py (-57734483/500000000) (-577295911/5000000000) pt91.1 hd7.1 (by norm_num)) (imul_px (-25861161/2000000000) (25861161/2000000000) pt91.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9948142233/10000000000) := sin_encl2 _ (1727/1024) (iadd (99172379/100000000) (9948142233/10000000000) (imul_nn (9932269251/10000000000) (4966555441/5000000000) pt91.2 hd7.1 (by norm_num)) (imul_nx (-15031351/10000000000) (15031351/10000000000) pt91.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-256799093/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1025286017/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (99172379/100000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9948142233/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-392267313/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-151924751/5000000000) := imul_px (-392267313/10000000000) (-151924751/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2939031403/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3039209343/10000000000) := imul_nn (2939031403/10000000000) (3039209343/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1034009937/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1340541601/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3558595499/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4143071227/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2286959/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4724977/16777216) := rpow_mid 8 (by norm_num) rp60 rp61 h1 h2
  have hx8r : (58667284215386833913/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (58667284215386833913/2048000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3684057/1048576) (3713319/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (903/256) (14631/1048576) (by norm_num) hx8
  have hc8r : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9211759307/10000000000) := cos_encl2 _ (903/256) (isub (-9317660569/10000000000) (-9211759307/10000000000) (imul_py (-4632580451/5000000000) (-4632129487/5000000000) pt92.1 hd8.1 (by norm_num)) (imul_nx (-52499667/10000000000) (52499667/10000000000) pt92.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3632906461/10000000000) := sin_encl2 _ (903/256) (iadd (-486478773/1250000000) (-3632906461/10000000000) (imul_py (-1881275729/5000000000) (-3762185187/10000000000) pt92.2 hd8.1 (by norm_num)) (imul_nx (-64639363/5000000000) (64639363/5000000000) pt92.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9317660569/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9211759307/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-486478773/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3632906461/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-262413811/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2511372071/10000000000) := imul_px (-262413811/1000000000) (-2511372071/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-137007297/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-990427509/10000000000) := imul_px (-137007297/1250000000) (-990427509/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-139029559/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (169711131/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2462537123/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1576321859/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4249307/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (4397731/16777216) := rpow_mid 9 (by norm_num) rp62 rp63 h1 h2
  have hx9r : (15497574250090091873/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (15497574250090091873/512000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5385329/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2637/512) (15247/1048576) (by norm_num) hx9
  have hc9r : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1093246621/2500000000) := cos_encl2 _ (2637/512) (isub (64205893/156250000) (1093246621/2500000000) (imul_nn (4240857631/10000000000) (848261201/2000000000) pt93.1 hd9.1 (by norm_num)) (imul_nx (-131680479/10000000000) (131680479/10000000000) pt93.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4496690771/5000000000) := sin_encl2 _ (2637/512) (iadd (-9117681787/10000000000) (-4496690771/5000000000) (imul_py (-4528005173/5000000000) (-9055052983/10000000000) pt93.2 hd9.1 (by norm_num)) (imul_px (-61671441/10000000000) (61671441/10000000000) pt93.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (64205893/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1093246621/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9117681787/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4496690771/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (208153191/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1146269931/10000000000) := imul_nn (208153191/2000000000) (1146269931/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-597493527/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-455565919/2000000000) := imul_px (-597493527/2500000000) (-455565919/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (484647719/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (657990531/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (14512603/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (874814123/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1989251/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1031063/4194304) := rpow_mid 10 (by norm_num) rp64 rp65 h1 h2
  have hx10r : (6496283322861461243/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (6496283322861461243/204800000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159437/524288) (175411/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (327/1024) (7987/524288) (by norm_num) hx10
  have hc10r : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9542266019/10000000000) := cos_encl2 _ (327/1024) (isub (2361378571/2500000000) (9542266019/10000000000) (imul_nn (296666853/312500000) (9494441007/10000000000) pt94.1 hd10.1 (by norm_num)) (imul_px (-11956253/2500000000) (11956253/2500000000) pt94.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (65679993/200000000) := sin_encl2 _ (327/1024) (iadd (149717943/500000000) (65679993/200000000) (imul_nn (3138997113/10000000000) (3139361397/10000000000) pt94.2 hd10.1 (by norm_num)) (imul_px (-144638253/10000000000) (144638253/10000000000) pt94.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2361378571/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9542266019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (149717943/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (65679993/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (447976559/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2345723493/10000000000) := imul_nn (447976559/2000000000) (2345723493/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (710073871/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (40364391/500000000) := imul_nn (710073871/10000000000) (40364391/500000000) hp10 hs10 (by norm_num)
  have hS10 : (1362265257/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (732340911/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (391318443/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1682101943/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (937107/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (972885/4194304) := rpow_mid 11 (by norm_num) rp66 rp67 h1 h2
  have hx11r : (33825909665717002721/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (846457031298139839/25600000000000000) := imul_nn (33825909665717002721/1024000000000000000) (846457031298139839/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1695355/1048576) (1728901/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (209/128) (16773/1048576) (by norm_num) hx11
  have hc11r : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-92006541/2000000000) := cos_encl2 _ (209/128) (isub (-389708287/5000000000) (-92006541/2000000000) (imul_py (-123952857/2000000000) (-309842497/5000000000) pt95.1 hd11.1 (by norm_num)) (imul_px (-159652289/10000000000) (159652289/10000000000) pt95.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990689871/10000000000) := sin_encl2 _ (209/128) (iadd (4984792749/5000000000) (9990689871/10000000000) (imul_nn (1995899847/2000000000) (4990388067/5000000000) pt95.2 hd11.1 (by norm_num)) (imul_nx (-9913737/10000000000) (9913737/10000000000) pt95.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-389708287/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-92006541/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4984792749/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9990689871/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-180788683/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-102782217/10000000000) := imul_px (-180788683/10000000000) (-102782217/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (139215117/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2317379073/10000000000) := imul_nn (139215117/625000000) (2317379073/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2543741831/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1779461169/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1505039379/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (499935127/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (443753/2097152) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (230661/1048576) := rpow_mid 12 (by norm_num) rp68 rp69 h1 h2
  have hx12r : (70106671310442408419/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (877172047375479229/25600000000000000) := imul_nn (70106671310442408419/2048000000000000000) (877172047375479229/25600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (738053/262144) (746747/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (725/256) (4347/262144) (by norm_num) hx12
  have hc12r : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9472846169/10000000000) := cos_encl2 _ (725/256) (isub (-9575189807/10000000000) (-9472846169/10000000000) (imul_py (-238116819/250000000) (-595210201/625000000) pt96.1 hd12.1 (by norm_num)) (imul_px (-50517047/10000000000) (50517047/10000000000) pt96.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3204351953/10000000000) := sin_encl2 _ (725/256) (iadd (1444023769/5000000000) (3204351953/10000000000) (imul_nn (38074879/125000000) (3046409171/10000000000) pt96.2 hd12.1 (by norm_num)) (imul_nx (-78971391/5000000000) (78971391/5000000000) pt96.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9575189807/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9472846169/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1444023769/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (3204351953/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2106306893/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-100221727/500000000) := imul_px (-2106306893/10000000000) (-100221727/500000000) hp12 hc12 (by norm_num)
  have hi12 : (12222097/200000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (44054927/625000000) := imul_nn (12222097/200000000) (44054927/625000000) hp12 hs12 (by norm_num)
  have hS12 : (218717469/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (777243899/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (452647951/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (588044981/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-607221797/10000000000) (-164038101/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (49884986881/10000000000) (64868711967/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-6318920679/2500000000) (-300665181/125000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (375032537/156250000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (20325729693/5000000000) := iadd (375032537/156250000) (20325729693/5000000000) (iadd (12319441271/2500000000) (32352336933/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (1205210147/2000000000) (21434929403/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-918820283/5000000000) (-1357943853/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (36666291/50000000) (132164781/156250000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (-268637849/2500000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (15939311769/10000000000) := isub (-268637849/2500000000) (15939311769/10000000000) (isub (1845998647/2500000000) (23272569969/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (39/64) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (7/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (93957869/1250000000) (822776131/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (2104626603/2500000000) (971961827/1000000000) hT hi12 (by norm_num)
  have hY := iadd (2292542341/2500000000) (10542394401/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1815249837/625000000) (-13806423749/5000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-137671647/5000000000) (-114582159/5000000000) hM hi12 (by norm_num)
  have hYI := isub (-14407416537/5000000000) (-6834376051/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-125/512) (-117/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-95191192627/500000000) (-950016776323/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (30134735107/10000000000) (1765/512) hT h2s (by norm_num)
  have g1 := imul_nx (47606161001/1250000000) (401003730367/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (1841548277/10000000000) (303738071/1250000000) hwi hi12 (by norm_num)
  have hZ := iadd (76538167257/2000000000) (80686726987/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1815249837/2500000000) (-604031039/1000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-16774564169/1250000000) (-58055985959/5000000000) hw hi12 (by norm_num)
  have hZI := isub (10885097257/1000000000) (64078101481/5000000000) g3 g4 (by norm_num)
  have hPR2 : (10694230209/5000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (38867997169/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (13350110237/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (15618350969/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10694230209/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (13350110237/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (39/64) (5/8) (1765/128) (230661/1048576) (10694230209/5000000000) (13350110237/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (869/64) ≤ t) (h4 : t ≤ (13931/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (869/64) ≤ t ∧ t ≤ (13931/1024) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp99 rp100 h1 h2
  have hx2r : (301172449952891583/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4828116686196489227/512000000000000000) := imul_nn (301172449952891583/32000000000000000) (4828116686196489227/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (820105/262144) (824951/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3213/1024) (2423/262144) (by norm_num) hx2
  have hc2r : (-2000056857/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4999568329/5000000000) := cos_encl2 _ (3213/1024) (isub (-2000056857/2000000000) (-4999568329/5000000000) (imul_py (-4999962027/5000000000) (-9999496889/10000000000) pt98.1 hd2.1 (by norm_num)) (imul_px (-360231/10000000000) (360231/10000000000) pt98.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-26728883/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (65701363/5000000000) := sin_encl2 _ (3213/1024) (iadd (-26728883/5000000000) (65701363/5000000000) (imul_nn (38971647/10000000000) (38973313/10000000000) pt98.2 hd2.1 (by norm_num)) (imul_nx (-92429413/10000000000) (92429413/10000000000) pt98.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2000056857/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4999568329/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-26728883/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (65701363/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6484383503/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3172352887/5000000000) := imul_px (-6484383503/10000000000) (-3172352887/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-34663081/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (17040829/2000000000) := imul_px (-34663081/10000000000) (17040829/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3515616497/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1827647113/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-34663081/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (17040829/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp102 rp103 h1 h2
  have hx3r : (477347039425888841/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15304767793447825069/1024000000000000000) := imul_nn (477347039425888841/32000000000000000) (15304767793447825069/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2464911/1048576) (2495345/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1211/512) (15217/1048576) (by norm_num) hx3
  have hc3r : (-7236383621/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3516132207/5000000000) := cos_encl2 _ (1211/512) (isub (-7236383621/10000000000) (-3516132207/5000000000) (imul_py (-356734983/500000000) (-57071587/80000000) pt101.1 hd3.1 (by norm_num)) (imul_px (-101683961/10000000000) (101683961/10000000000) pt101.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (862822637/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (7110397329/10000000000) := sin_encl2 _ (1211/512) (iadd (862822637/1250000000) (7110397329/10000000000) (imul_nn (7006120301/10000000000) (1751714531/2500000000) pt101.2 hd3.1 (by norm_num)) (imul_nx (-20707841/2000000000) (20707841/2000000000) pt101.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7236383621/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3516132207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (862822637/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (7110397329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1820920169/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3419670247/10000000000) := imul_px (-1820920169/5000000000) (-3419670247/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3356607461/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (894608867/2500000000) := imul_nn (3356607461/10000000000) (894608867/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-126223841/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (235623979/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (166097219/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3663639613/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp105 rp106 h1 h2
  have hx4r : (602344899906187251/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (965623337238679309/51200000000000000) := imul_nn (602344899906187251/32000000000000000) (965623337238679309/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6560841/1048576) (6599607/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (3213/512) (19383/1048576) (by norm_num) hx4
  have hc4r : (499827347/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000227411/2000000000) := cos_encl2 _ (3213/512) (isub (499827347/500000000) (2000227411/2000000000) (imul_nn (4998993889/5000000000) (9999696217/10000000000) pt104.1 hd4.1 (by norm_num)) (imul_nx (-720419/5000000000) (720419/5000000000) pt104.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-262791111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (106912363/10000000000) := sin_encl2 _ (3213/512) (iadd (-262791111/10000000000) (106912363/10000000000) (imul_py (-77946033/10000000000) (-15586543/2000000000) pt104.2 hd4.1 (by norm_num)) (imul_px (-92422539/5000000000) (92422539/5000000000) pt104.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (499827347/500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2000227411/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-262791111/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (106912363/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4024834333/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2102480851/5000000000) := imul_nn (4024834333/10000000000) (2102480851/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-110490093/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (5618891/1250000000) := imul_px (-110490093/10000000000) (5618891/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (974652623/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4440585681/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3211454287/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3708590741/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp108 rp109 h1 h2
  have hx5r : (1398601545904422123/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2242107955813184569/102400000000000000) := imul_nn (1398601545904422123/64000000000000000) (2242107955813184569/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3149493/1048576) (3194187/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6195/2048) (22347/1048576) (by norm_num) hx5
  have hc5r : (-9956806439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4952463103/5000000000) := cos_encl2 _ (6195/2048) (isub (-9956806439/10000000000) (-4952463103/5000000000) (imul_py (-9931994079/10000000000) (-4964869283/5000000000) pt107.1 hd5.1 (by norm_num)) (imul_px (-620309/250000000) (620309/250000000) pt107.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (476162007/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1375924961/10000000000) := sin_encl2 _ (6195/2048) (iadd (476162007/5000000000) (1375924961/10000000000) (imul_nn (36374759/312500000) (1164256687/10000000000) pt107.2 hd5.1 (by norm_num)) (imul_nx (-105834137/5000000000) (105834137/5000000000) pt107.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9956806439/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4952463103/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (476162007/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1375924961/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-364136323/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3444704429/10000000000) := imul_px (-364136323/1000000000) (-3444704429/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (331196283/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (503197747/10000000000) := imul_nn (331196283/10000000000) (503197747/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (128623631/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (248970313/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (354265057/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (526473561/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp111 rp112 h1 h2
  have hx6r : (1557038978758368149/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4992200233165686559/204800000000000000) := imul_nn (1557038978758368149/64000000000000000) (4992200233165686559/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1436333/262144) (1448787/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (5635/1024) (6227/262144) (by norm_num) hx6
  have hc6r : (3469115621/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3637219213/5000000000) := cos_encl2 _ (5635/1024) (isub (3469115621/5000000000) (3637219213/5000000000) (imul_nn (88816653/125000000) (1776834357/2500000000) pt110.1 hd6.1 (by norm_num)) (imul_nx (-83550499/5000000000) (83550499/5000000000) pt110.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-56276873/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3431898991/5000000000) := sin_encl2 _ (5635/1024) (iadd (-56276873/78125000) (-3431898991/5000000000) (imul_py (-3517305599/5000000000) (-219769579/312500000) pt110.2 hd6.1 (by norm_num)) (imul_px (-84414273/5000000000) (84414273/5000000000) pt110.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3469115621/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (3637219213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-56276873/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-3431898991/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (214085287/1000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1186930083/5000000000) := imul_nn (214085287/1000000000) (1186930083/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2350691237/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1058942913/5000000000) := imul_px (-2350691237/10000000000) (-1058942913/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (599525033/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1684870709/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1191959333/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1046951331/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp114 rp115 h1 h2
  have hx7r : (1690995919528255351/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6777118571625494481/256000000000000000) := imul_nn (1690995919528255351/64000000000000000) (6777118571625494481/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (337921/262144) (351487/262144) hx7r (by norm_num)
  have hd7 := dtrig _ (2693/2048) (6783/262144) (by norm_num) hx7
  have hc7r : (455910171/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2781053789/10000000000) := cos_encl2 _ (2693/2048) (isub (455910171/2000000000) (2781053789/10000000000) (imul_nn (316234841/1250000000) (632681479/2500000000) pt113.1 hd7.1 (by norm_num)) (imul_px (-250327873/10000000000) (250327873/10000000000) pt113.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9605751529/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9739955689/10000000000) := sin_encl2 _ (2693/2048) (iadd (9605751529/10000000000) (9739955689/10000000000) (imul_nn (4835617147/5000000000) (2418618231/2500000000) pt113.2 hd7.1 (by norm_num)) (imul_px (-13096553/2000000000) (13096553/2000000000) pt113.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (455910171/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (2781053789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9605751529/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9739955689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (79462731/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (824182371/10000000000) := imul_nn (79462731/1250000000) (824182371/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (535754137/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (360811961/1250000000) := imul_nn (535754137/2000000000) (360811961/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (151690099/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4193923789/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1935365009/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (99607967/200000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp117 rp118 h1 h2
  have hx8r : (1807034699718964969/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (28968700117154207837/1024000000000000000) := imul_nn (1807034699718964969/64000000000000000) (28968700117154207837/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1626225/524288) (1655183/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6409/2048) (14479/524288) (by norm_num) hx8
  have hc8r : (-10002624651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4996037177/5000000000) := cos_encl2 _ (6409/2048) (isub (-10002624651/10000000000) (-4996037177/5000000000) (imul_py (-9999256039/10000000000) (-4997721483/5000000000) pt116.1 hd8.1 (by norm_num)) (imul_px (-842153/2500000000) (842153/2500000000) pt116.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-7710639/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (199061331/5000000000) := sin_encl2 _ (6409/2048) (iadd (-7710639/500000000) (199061331/5000000000) (imul_nn (121931683/10000000000) (121978199/10000000000) pt116.2 hd8.1 (by norm_num)) (imul_nx (-276144463/10000000000) (276144463/10000000000) pt116.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10002624651/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4996037177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-7710639/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (199061331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-681746527/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-79772397/312500000) := imul_px (-681746527/2500000000) (-79772397/312500000) hp8 hc8 (by norm_num)
  have hi8 : (-42042577/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (10853901/1000000000) := imul_px (-42042577/10000000000) (10853901/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (2396999/78125000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (328241417/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3828687441/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (63611717/125000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp120 rp121 h1 h2
  have hx9r : (477347039426090449/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30609535586883293341/1024000000000000000) := imul_nn (477347039426090449/16000000000000000) (30609535586883293341/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (4929823/1048576) (4990689/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (1211/256) (30433/1048576) (by norm_num) hx9
  have hc9r : (-13684071/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (235486059/5000000000) := cos_encl2 _ (1211/256) (isub (-13684071/1250000000) (235486059/5000000000) (imul_nn (180711703/10000000000) (180787847/10000000000) pt119.1 hd9.1 (by norm_num)) (imul_nx (-290184271/10000000000) (290184271/10000000000) pt119.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2500903173/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988907583/10000000000) := sin_encl2 _ (1211/256) (iadd (-2500903173/2500000000) (-9988907583/10000000000) (imul_py (-1999673131/2000000000) (-499707731/500000000) pt119.2 hd9.1 (by norm_num)) (imul_px (-5247037/10000000000) (5247037/10000000000) pt119.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-13684071/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (235486059/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2500903173/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9988907583/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-13863537/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (119287221/10000000000) := imul_px (-13863537/5000000000) (119287221/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1266851171/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2362088129/10000000000) := imul_px (-1266851171/5000000000) (-2362088129/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (139544399/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (880247153/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1294985099/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2726849231/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-132037073/2000000000) (-47968387/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (17583469547/10000000000) (1854869953/500000000) hT hI9 (by norm_num)
  have e3 := icmul (-124771833/5000000000) (1073584989/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (4168435129/2500000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (1523001891/400000000) := iadd (4168435129/2500000000) (1523001891/400000000) (iadd (8461642091/5000000000) (18500731143/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (757900517/2000000000) (23950631033/10000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-511284231/5000000000) (-445151127/10000000000) hM hI9 (by norm_num)
  have f3 := icmul (-11401660539/5000000000) (-21258793161/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (25493446873/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (47776520573/10000000000) := isub (25493446873/10000000000) (47776520573/10000000000) (isub (264665857/625000000) (4994639899/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-11183177/2500000000) (10397653/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-17234866859/5000000000) (-8018181969/2500000000) hT hi9 (by norm_num)
  have hY := iadd (-17257233213/5000000000) (-32062330223/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-188606381/5000000000) (1622842067/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (405983897/5000000000) (950138379/10000000000) hM hi9 (by norm_num)
  have hYI := isub (-1327351141/10000000000) (810874273/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-63/256) (-55/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-926641507149/5000000000) (-14420337677/78125000) hm hsq (by norm_num)
  have hwi := imul_nn (869/256) (21257019043/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-22107298051/10000000000) (5138611529/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-10771791787/10000000000) (-8018181969/10000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-16439544919/5000000000) (-71989261/250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-117878989/10000000000) (253569073/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (43599498807/1000000000) (117391687843/2500000000) hw hi9 (by norm_num)
  have hZI := isub (-469684630361/10000000000) (-108871962481/2500000000) g3 g4 (by norm_num)
  have hPR2 : (32400469609/10000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (55305617799/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (20739077973/10000000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (22203950619/5000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (32400469609/10000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (20739077973/10000000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (5/8) (21/32) (13931/1024) (132791/524288) (32400469609/10000000000) (20739077973/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (13931/1024) ≤ t) (h4 : t ≤ (6979/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13931/1024) ≤ t ∧ t ≤ (6979/512) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp99 rp100 h1 h2
  have hx2r : (4828116686183812017/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2418737086567030243/256000000000000000) := imul_nn (4828116686183812017/512000000000000000) (2418737086567030243/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (103105/32768) (103711/32768) hx2r (by norm_num)
  have hd2 := dtrig _ (6463/2048) (303/32768) (by norm_num) hx2
  have hc2r : (-200006127/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4998629291/5000000000) := cos_encl2 _ (6463/2048) (isub (-200006127/200000000) (-4998629291/5000000000) (imul_py (-1999799241/2000000000) (-9998568727/10000000000) pt122.1 hd2.1 (by norm_num)) (imul_nx (-262029/2000000000) (262029/2000000000) pt122.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-234144891/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6152609/1250000000) := sin_encl2 _ (6463/2048) (iadd (-234144891/10000000000) (-6152609/1250000000) (imul_py (-141685911/10000000000) (-35419963/2500000000) pt122.2 hd2.1 (by norm_num)) (imul_nx (-4622949/500000000) (4622949/500000000) pt122.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-200006127/200000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4998629291/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-234144891/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-6152609/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-648439781/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6343514087/10000000000) := imul_px (-648439781/1000000000) (-6343514087/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-151824211/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-31231891/10000000000) := imul_px (-151824211/10000000000) (-31231891/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (351560219/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3656485913/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-151824211/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-31231891/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp102 rp103 h1 h2
  have hx3r : (7652383896711228359/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7667215162620944021/512000000000000000) := imul_nn (7652383896711228359/512000000000000000) (7667215162620944021/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2495007/1048576) (2525665/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (4903/2048) (15329/1048576) (by norm_num) hx3
  have hc3r : (-3716477259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7233399857/10000000000) := cos_encl2 _ (4903/2048) (isub (-3716477259/5000000000) (-7233399857/10000000000) (imul_py (-1466713801/2000000000) (-733278537/1000000000) pt123.1 hd3.1 (by norm_num)) (imul_px (-99385513/10000000000) (99385513/10000000000) pt123.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6690503499/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6905646991/10000000000) := sin_encl2 _ (4903/2048) (iadd (6690503499/10000000000) (6905646991/10000000000) (imul_nn (3398856009/5000000000) (849804809/1250000000) pt123.2 hd3.1 (by norm_num)) (imul_nx (-107208519/10000000000) (107208519/10000000000) pt123.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-3716477259/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7233399857/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6690503499/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6905646991/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3740768181/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1758739491/5000000000) := imul_px (-3740768181/10000000000) (-1758739491/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1626738871/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1737695587/5000000000) := imul_nn (1626738871/5000000000) (1737695587/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-225165991/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (139006931/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (3101653531/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3444159283/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp105 rp106 h1 h2
  have hx4r : (9656233372374101949/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (483747417313096181/25600000000000000) := imul_nn (9656233372374101949/512000000000000000) (483747417313096181/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (10285/1048576) (49107/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (29/1024) (19411/1048576) (by norm_num) hx4
  have hc4r : (4994517717/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10001231959/10000000000) := cos_encl2 _ (29/1024) (isub (4994517717/5000000000) (10001231959/10000000000) (imul_nn (399771093/400000000) (2498997517/2500000000) pt124.1 hd4.1 (by norm_num)) (imul_px (-5241891/10000000000) (5241891/10000000000) pt124.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (98073259/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (468208761/10000000000) := sin_encl2 _ (29/1024) (iadd (98073259/10000000000) (468208761/10000000000) (imul_nn (1132467/40000000) (28316527/1000000000) pt124.2 hd4.1 (by norm_num)) (imul_px (-185043491/10000000000) (185043491/10000000000) pt124.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4994517717/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10001231959/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (98073259/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (468208761/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (251363127/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1051250401/2500000000) := imul_nn (251363127/625000000) (1051250401/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1233953/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (24607201/1250000000) := imul_nn (1233953/312500000) (24607201/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (3796644041/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (868801707/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3141140027/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3641016891/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp108 rp109 h1 h2
  have hx5r : (22421079558106449477/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1123226719088379521/51200000000000000) := imul_nn (22421079558106449477/1024000000000000000) (1123226719088379521/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3193991/1048576) (3238777/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3141/1024) (22393/1048576) (by norm_num) hx5
  have hc5r : (-9988310569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1990873931/2000000000) := cos_encl2 _ (3141/1024) (isub (-9988310569/10000000000) (-1990873931/2000000000) (imul_py (-2493119283/2500000000) (-2492550773/2500000000) pt125.1 hd5.1 (by norm_num)) (imul_px (-15833437/10000000000) (15833437/10000000000) pt125.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (264139937/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (477192993/5000000000) := sin_encl2 _ (3141/1024) (iadd (264139937/5000000000) (477192993/5000000000) (imul_nn (185312099/2500000000) (92677183/1250000000) pt125.2 hd5.1 (by norm_num)) (imul_nx (-106484261/5000000000) (106484261/5000000000) pt125.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9988310569/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1990873931/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (264139937/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (477192993/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1826442397/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1730949859/5000000000) := imul_px (-1826442397/5000000000) (-1730949859/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (183723531/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (349034207/10000000000) := imul_nn (183723531/10000000000) (349034207/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (143759247/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (882108817/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1662431779/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1995025549/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp111 rp112 h1 h2
  have hx6r : (24961001165803022651/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2500937867149761431/102400000000000000) := imul_nn (24961001165803022651/1024000000000000000) (2500937867149761431/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (90537/16384) (91319/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (5683/1024) (391/16384) (by norm_num) hx6
  have hc6r : (908411823/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7588904183/10000000000) := cos_encl2 _ (5683/1024) (isub (908411823/1250000000) (7588904183/10000000000) (imul_nn (928380201/1250000000) (7429157159/10000000000) pt126.1 hd6.1 (by norm_num)) (imul_nx (-9984189/625000000) (9984189/625000000) pt126.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3435572329/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1302929719/2000000000) := sin_encl2 _ (5683/1024) (iadd (-3435572329/5000000000) (-1302929719/2000000000) (imul_py (-1673462427/2500000000) (-1338388709/2000000000) pt126.2 hd6.1 (by norm_num)) (imul_px (-3545899/200000000) (3545899/200000000) pt126.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (908411823/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7588904183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3435572329/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1302929719/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1121194143/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2476479459/10000000000) := imul_nn (1121194143/5000000000) (2476479459/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-560563429/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1005076341/5000000000) := imul_px (-560563429/2500000000) (-1005076341/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2386147533/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (839647069/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (541304921/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (123743651/625000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp114 rp115 h1 h2
  have hx7r : (27108474286476553849/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3395126732565811929/128000000000000000) := imul_nn (27108474286476553849/1024000000000000000) (3395126732565811929/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1405485/1048576) (1459667/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1399/1024) (27091/1048576) (by norm_num) hx7
  have hc7r : (1777962191/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (91383361/400000000) := cos_encl2 _ (1399/1024) (isub (1777962191/10000000000) (91383361/400000000) (imul_nn (2030934083/10000000000) (2031612133/10000000000) pt127.1 hd7.1 (by norm_num)) (imul_px (-63242973/2500000000) (63242973/2500000000) pt127.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9735696411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (307623179/312500000) := sin_encl2 _ (1399/1024) (iadd (9735696411/10000000000) (307623179/312500000) (imul_nn (2447046281/2500000000) (1958290603/2000000000) pt127.2 hd7.1 (by norm_num)) (imul_px (-52488713/10000000000) (52488713/10000000000) pt127.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1777962191/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (91383361/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9735696411/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (307623179/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (495823047/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (677050507/10000000000) := imul_nn (495823047/10000000000) (677050507/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1357504307/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2917312589/10000000000) := imul_nn (1357504307/5000000000) (2917312589/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (144098529/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4035638783/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (474702307/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (979442201/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp117 rp118 h1 h2
  have hx8r : (28968700117128769831/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14512422519389793733/512000000000000000) := imul_nn (28968700117128769831/1024000000000000000) (14512422519389793733/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (827589/262144) (842043/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (3261/1024) (7227/262144) (by norm_num) hx8
  have hc8r : (-2500652703/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9975124549/10000000000) := cos_encl2 _ (3261/1024) (isub (-2500652703/2500000000) (-9975124549/10000000000) (imul_py (-4995383013/5000000000) (-1997393867/2000000000) pt128.1 hd8.1 (by norm_num)) (imul_nx (-5922393/5000000000) (5922393/5000000000) pt128.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-705077899/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7702371/500000000) := sin_encl2 _ (3261/1024) (iadd (-705077899/10000000000) (-7702371/500000000) (imul_py (-429644297/10000000000) (-214740511/5000000000) pt128.2 hd8.1 (by norm_num)) (imul_nx (-137716801/5000000000) (137716801/5000000000) pt128.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2500652703/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9975124549/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-705077899/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7702371/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-545396467/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2548386467/10000000000) := imul_px (-545396467/2000000000) (-2548386467/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-12013957/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-39355133/10000000000) := imul_px (-12013957/625000000) (-39355133/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (30997649/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (371813079/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (450674393/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (37951999/78125000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp120 rp121 h1 h2
  have hx9r : (7652383896714460351/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15334430325235697669/512000000000000000) := imul_nn (7652383896714460351/256000000000000000) (15334430325235697669/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1247643/262144) (1262949/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (9807/2048) (7653/262144) (by norm_num) hx9
  have hc9r : (469699307/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1052207567/10000000000) := cos_encl2 _ (9807/2048) (isub (469699307/10000000000) (1052207567/10000000000) (imul_nn (152158253/2000000000) (761115609/10000000000) pt129.1 hd9.1 (by norm_num)) (imul_nx (-145545979/5000000000) (145545979/5000000000) pt129.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9993212999/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-621532757/625000000) := sin_encl2 _ (9807/2048) (iadd (-9993212999/10000000000) (-621532757/625000000) (imul_py (-4985496541/5000000000) (-9966744029/10000000000) pt129.2 hd9.1 (by norm_num)) (imul_px (-22219917/10000000000) (22219917/10000000000) pt129.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (469699307/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1052207567/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9993212999/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-621532757/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (111070319/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (266501799/10000000000) := imul_nn (111070319/10000000000) (266501799/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-15819177/62500000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-29394909/125000000) := imul_px (-15819177/62500000) (-29394909/125000000) hp9 hs9 (by norm_num)
  have hS9 : (66514641/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (350750823/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (134290853/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (156641447/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp131 rp132 h1 h2
  have hx10r : (3207731293048701541/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8034870682005836151/256000000000000000) := imul_nn (3207731293048701541/102400000000000000) (8034870682005836151/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (811697/131072) (819663/131072) hx10r (by norm_num)
  have hd10 := dtrig _ (12745/2048) (3983/131072) (by norm_num) hx10
  have hc10r : (155611531/156250000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (100002151/100000000) := cos_encl2 _ (12745/2048) (isub (155611531/156250000) (100002151/100000000) (imul_nn (9977372143/10000000000) (9981980941/10000000000) pt130.1 hd10.1 (by norm_num)) (imul_nx (-18234159/10000000000) (18234159/10000000000) pt130.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-451689157/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9263713/312500000) := sin_encl2 _ (12745/2048) (iadd (-451689157/5000000000) (-9263713/312500000) (imul_py (-60004709/1000000000) (-14994251/250000000) pt130.2 hd10.1 (by norm_num)) (imul_px (-37916403/1250000000) (37916403/1250000000) pt130.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (155611531/156250000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (100002151/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-451689157/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-9263713/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (549428869/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2371425973/10000000000) := imul_nn (549428869/2500000000) (2371425973/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-26778109/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-1635403/250000000) := imul_px (-26778109/1250000000) (-1635403/250000000) hp10 hs10 (by norm_num)
  have hS10 : (61594351/250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (515647511/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (13439093/156250000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (305105879/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1546942533/10000000000) (-423461163/5000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (5850625143/5000000000) (665416853/200000000) hT hI10 (by norm_num)
  have e3 := icmul (549428869/250000000) (2371425973/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (32131462513/10000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (28069090027/5000000000) := iadd (32131462513/10000000000) (28069090027/5000000000) (iadd (10154307753/10000000000) (8105980081/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16759197339/5000000000) (56229749677/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-915317637/10000000000) (-147830023/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (-26778109/125000000) (-1635403/25000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (8617053981/2500000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (29643658017/5000000000) := isub (8617053981/2500000000) (29643658017/5000000000) (isub (8453513681/2500000000) (28572533657/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-44464237/500000000) (-377732347/5000000000) hM hr10 (by norm_num)
  have u2 := imul_px (-584013821/2000000000) (-889953093/10000000000) hT hi10 (by norm_num)
  have hY := iadd (-761870769/2000000000) (-1645417787/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (29898803023/10000000000) (32324573957/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (22486791/10000000000) (80334327/10000000000) hM hi10 (by norm_num)
  have hYI := isub (3727308587/1250000000) (16151043583/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-63/256) (-55/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1860464210511/10000000000) (-1852970514297/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (8502807617/2500000000) (42596435547/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-88239063013/2000000000) (-25451887349/625000000) hw hr10 (by norm_num)
  have g2 := imul_px (-228130399/2500000000) (-222488273/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-442107836661/10000000000) (-407452685857/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1494940151/2000000000) (5050714681/5000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (12121414151/10000000000) (2490985671/625000000) hw hi10 (by norm_num)
  have hZI := isub (-32381069981/10000000000) (-2019984789/10000000000) g3 g4 (by norm_num)
  have hPR2 : (29269939433/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (54647417929/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (18047330091/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (277257803/62500000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (29269939433/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (18047330091/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (5/8) (21/32) (6979/512) (3978507/16777216) (29269939433/10000000000) (18047330091/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (869/64) ≤ t) (h4 : t ≤ (6979/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (869/64) ≤ t ∧ t ≤ (6979/512) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp134 rp135 h1 h2
  have hx2r : (301172449952891583/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2418737086567030243/256000000000000000) := imul_nn (301172449952891583/32000000000000000) (2418737086567030243/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (820105/262144) (829815/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6445/2048) (4855/262144) (by norm_num) hx2
  have hc2r : (-1000085167/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4998571947/5000000000) := cos_encl2 _ (6445/2048) (isub (-1000085167/1000000000) (-4998571947/5000000000) (imul_py (-9999855279/10000000000) (-1999628057/2000000000) pt133.1 hd2.1 (by norm_num)) (imul_nx (-996391/10000000000) (996391/10000000000) pt133.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-746877/31250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (32852583/2500000000) := sin_encl2 _ (6445/2048) (iadd (-746877/31250000) (32852583/2500000000) (imul_py (-6724971/1250000000) (-2689527/500000000) pt133.2 hd2.1 (by norm_num)) (imul_nx (-23150109/1250000000) (23150109/1250000000) pt133.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1000085167/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4998571947/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-746877/31250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (32852583/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3172898487/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1241502841/2000000000) := imul_px (-3172898487/5000000000) (-1241502841/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-151652039/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (20845807/2500000000) := imul_px (-151652039/10000000000) (20845807/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1827101513/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (758497159/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-151652039/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (20845807/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp137 rp138 h1 h2
  have hx3r : (477347039425888841/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7667215162620944021/512000000000000000) := imul_nn (477347039425888841/32000000000000000) (7667215162620944021/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2464911/1048576) (2526065/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2437/1024) (30577/1048576) (by norm_num) hx3
  have hc3r : (-74378241/100000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7032239257/10000000000) := cos_encl2 _ (2437/1024) (isub (-74378241/100000000) (-7032239257/10000000000) (imul_py (-904571257/1250000000) (-7233493301/10000000000) pt136.1 hd3.1 (by norm_num)) (imul_px (-50313511/2500000000) (50313511/2500000000) pt136.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (417977599/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3556309959/5000000000) := sin_encl2 _ (2437/1024) (iadd (417977599/625000000) (3556309959/5000000000) (imul_nn (6898663583/10000000000) (6901597919/10000000000) pt136.2 hd3.1 (by norm_num)) (imul_nx (-211021999/10000000000) (211021999/10000000000) pt136.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74378241/100000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7032239257/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (417977599/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3556309959/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1808444611/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3304248117/10000000000) := imul_px (-1808444611/5000000000) (-3304248117/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (125693261/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1729373939/5000000000) := imul_nn (125693261/400000000) (1729373939/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (9328451/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (244118839/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1495339743/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1771065553/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp140 rp141 h1 h2
  have hx4r : (602344899906187251/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (483747417313096181/25600000000000000) := imul_nn (602344899906187251/32000000000000000) (483747417313096181/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6560833/1048576) (6637503/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12889/2048) (38335/1048576) (by norm_num) hx4
  have hc4r : (9989034789/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10003227649/10000000000) := cos_encl2 _ (12889/2048) (isub (9989034789/10000000000) (10003227649/10000000000) (imul_nn (4996394987/5000000000) (624967029/625000000) pt139.1 hd4.1 (by norm_num)) (imul_px (-751037/2000000000) (751037/2000000000) pt139.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-262924973/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (234143599/5000000000) := sin_encl2 _ (12889/2048) (iadd (-262924973/10000000000) (234143599/5000000000) (imul_nn (10264679/1000000000) (20543087/2000000000) pt139.2 hd4.1 (by norm_num)) (imul_px (-365571763/10000000000) (365571763/10000000000) pt139.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9989034789/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10003227649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-262924973/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (234143599/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (770259637/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4027527119/10000000000) := imul_nn (770259637/2000000000) (4027527119/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-105859579/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (47135771/2500000000) := imul_px (-105859579/10000000000) (47135771/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3888611989/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4515764797/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2884819907/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (373067419/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp143 rp144 h1 h2
  have hx5r : (1398601545904422123/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1123226719088379521/51200000000000000) := imul_nn (1398601545904422123/64000000000000000) (1123226719088379521/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (98413/32768) (101203/32768) hx5r (by norm_num)
  have hd5 := dtrig _ (3119/1024) (1395/32768) (by norm_num) hx5
  have hc5r : (-999492483/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396182031/400000000) := cos_encl2 _ (3119/1024) (isub (-999492483/1000000000) (-396182031/400000000) (imul_py (-622140501/625000000) (-9945227589/10000000000) pt142.1 hd5.1 (by norm_num)) (imul_px (-20338407/5000000000) (20338407/5000000000) pt142.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (265422003/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1379254777/10000000000) := sin_encl2 _ (3119/1024) (iadd (265422003/5000000000) (1379254777/10000000000) (imul_nn (954616467/10000000000) (238870579/2500000000) pt142.2 hd5.1 (by norm_num)) (imul_nx (-423772461/10000000000) (423772461/10000000000) pt142.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-999492483/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-396182031/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (265422003/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1379254777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-69520137/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1637807107/5000000000) := imul_px (-69520137/200000000) (-1637807107/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (175559721/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (119918337/2500000000) := imul_nn (175559721/10000000000) (119918337/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (412605139/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1240150583/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (765094907/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2105173769/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp146 rp147 h1 h2
  have hx6r : (1557038978758368149/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2500937867149761431/102400000000000000) := imul_nn (1557038978758368149/64000000000000000) (2500937867149761431/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (89769/16384) (91319/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (5659/1024) (775/16384) (by norm_num) hx6
  have hc6r : (6937327719/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7595026753/10000000000) := cos_encl2 _ (5659/1024) (isub (6937327719/10000000000) (7595026753/10000000000) (imul_nn (3631055219/5000000000) (3635122017/5000000000) pt145.1 hd6.1 (by norm_num)) (imul_nx (-324782719/10000000000) (324782719/10000000000) pt145.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-288400603/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6514535851/10000000000) := sin_encl2 _ (5659/1024) (iadd (-288400603/400000000) (-6514535851/10000000000) (imul_py (-3433058101/5000000000) (-1714608681/2500000000) pt145.2 hd6.1 (by norm_num)) (imul_px (-343898873/10000000000) (343898873/10000000000) pt145.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6937327719/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7595026753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-288400603/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6514535851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2024011769/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1171757611/5000000000) := imul_nn (2024011769/10000000000) (1171757611/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-444943267/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1900659413/10000000000) := imul_px (-444943267/2000000000) (-1900659413/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (609154227/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (716733161/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (835663293/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3695501/16000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp149 rp150 h1 h2
  have hx7r : (1690995919528255351/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3395126732565811929/128000000000000000) := imul_nn (1690995919528255351/64000000000000000) (3395126732565811929/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1351585/1048576) (1459295/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2745/2048) (53855/1048576) (by norm_num) hx7
  have hc7r : (1781260937/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (348039699/1250000000) := cos_encl2 _ (2745/2048) (isub (1781260937/10000000000) (348039699/1250000000) (imul_nn (2281282849/10000000000) (892303/3906250) pt148.1 hd7.1 (by norm_num)) (imul_px (-62502739/1250000000) (62502739/1250000000) pt148.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9605442091/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1231615767/1250000000) := sin_encl2 _ (2745/2048) (iadd (9605442091/10000000000) (1231615767/1250000000) (imul_nn (1944552763/2000000000) (2433901103/2500000000) pt148.2 hd7.1 (by norm_num)) (imul_px (-29330431/2500000000) (29330431/2500000000) pt148.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1781260937/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (348039699/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9605442091/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1231615767/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (467436263/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (155293551/2000000000) := imul_nn (467436263/10000000000) (155293551/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2520648077/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (549540717/2000000000) := imul_nn (2520648077/10000000000) (549540717/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2904053171/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (109003339/250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (335631137/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (505739171/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp152 rp153 h1 h2
  have hx8r : (1807034699718964969/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14512422519389793733/512000000000000000) := imul_nn (1807034699718964969/64000000000000000) (14512422519389793733/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (25413/8192) (26315/8192) hx8r (by norm_num)
  have hd8 := dtrig _ (3233/1024) (451/8192) (by norm_num) hx8
  have hc8r : (-10007384627/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-311719329/312500000) := cos_encl2 _ (3233/1024) (isub (-10007384627/10000000000) (-311719329/312500000) (imul_py (-999877793/1000000000) (-399345009/400000000) pt151.1 hd8.1 (by norm_num)) (imul_nx (-8606697/10000000000) (8606697/10000000000) pt151.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-706802551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (197187013/5000000000) := sin_encl2 _ (3233/1024) (iadd (-706802551/10000000000) (197187013/5000000000) (imul_py (-156332721/10000000000) (-39023951/2500000000) pt151.2 hd8.1 (by norm_num)) (imul_nx (-55046983/1000000000) (55046983/1000000000) pt151.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10007384627/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-311719329/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-706802551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (197187013/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1278315533/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1194013133/5000000000) := imul_px (-1278315533/5000000000) (-1194013133/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-22571249/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (100752487/10000000000) := imul_px (-22571249/1250000000) (100752487/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (69484421/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (986053647/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1587870689/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (5158144197/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp155 rp156 h1 h2
  have hx9r : (477347039426090449/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15334430325235697669/512000000000000000) := imul_nn (477347039426090449/16000000000000000) (15334430325235697669/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2464799/524288) (2525665/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (9747/2048) (30433/524288) (by norm_num) hx9
  have hc9r : (-111903237/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (262134323/2500000000) := cos_encl2 _ (9747/2048) (isub (-111903237/10000000000) (262134323/2500000000) (imul_nn (46792221/1000000000) (93742369/2000000000) pt154.1 hd9.1 (by norm_num)) (imul_nx (-579825447/10000000000) (579825447/10000000000) pt154.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-10016216429/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9944974039/10000000000) := sin_encl2 _ (9747/2048) (iadd (-10016216429/10000000000) (-9944974039/10000000000) (imul_py (-9989009421/10000000000) (-9972181047/10000000000) pt154.2 hd9.1 (by norm_num)) (imul_px (-850219/312500000) (850219/312500000) pt154.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-111903237/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (262134323/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-10016216429/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9944974039/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-26461917/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (247949097/10000000000) := imul_px (-26461917/10000000000) (247949097/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-592137217/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-17565141/80000000) := imul_px (-592137217/2500000000) (-17565141/80000000) hp9 hs9 (by norm_num)
  have hS9 : (80240047/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2220056391/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (80719251/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (740625393/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp158 rp159 h1 h2
  have hx10r : (200094644581101259/6400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8034870682005836151/256000000000000000) := imul_nn (200094644581101259/6400000000000000) (8034870682005836151/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (3214957/524288) (3278739/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (12683/2048) (31891/524288) (by norm_num) hx10
  have hc10r : (9885959043/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2002821087/2000000000) := cos_encl2 _ (12683/2048) (isub (9885959043/10000000000) (2002821087/2000000000) (imul_nn (9940820049/10000000000) (9959244429/10000000000) pt157.1 hd10.1 (by norm_num)) (imul_nx (-27430503/5000000000) (27430503/5000000000) pt157.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-94231773/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-147226419/5000000000) := sin_encl2 _ (12683/2048) (iadd (-94231773/625000000) (-147226419/5000000000) (imul_py (-180382973/2000000000) (-900246341/10000000000) pt157.2 hd10.1 (by norm_num)) (imul_px (-605793503/10000000000) (605793503/10000000000) pt157.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9885959043/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2002821087/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-94231773/625000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (-147226419/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2030105079/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (552462077/2500000000) := imul_nn (2030105079/10000000000) (552462077/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (-2661691/80000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (-30233293/5000000000) := imul_px (-2661691/80000000) (-30233293/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2351065267/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4429904699/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (94896227/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1451017493/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp161 rp162 h1 h2
  have hx11r : (1041885496030485073/32000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16734911108866056477/512000000000000000) := imul_nn (1041885496030485073/32000000000000000) (16734911108866056477/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1198161/1048576) (1331119/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1235/1024) (66479/1048576) (by norm_num) hx11
  have hc11r : (2967624013/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (415936593/1000000000) := cos_encl2 _ (1235/1024) (isub (2967624013/10000000000) (415936593/1000000000) (imul_nn (1779955263/5000000000) (3567079417/10000000000) pt160.1 hd11.1 (by norm_num)) (imul_px (-592286513/10000000000) (592286513/10000000000) pt160.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2274308461/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9568309909/10000000000) := sin_encl2 _ (1235/1024) (iadd (2274308461/2500000000) (9568309909/10000000000) (imul_nn (2330846059/2500000000) (9342159517/10000000000) pt160.2 hd11.1 (by norm_num)) (imul_px (-28268799/1250000000) (28268799/1250000000) pt160.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (2967624013/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (415936593/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2274308461/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9568309909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (285378383/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (172442161/2000000000) := imul_nn (285378383/5000000000) (172442161/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (174965149/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (991725701/5000000000) := imul_nn (174965149/1000000000) (991725701/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (2921822033/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (330757219/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (17793061/80000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1221371597/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-363832941/2000000000) (-182613877/2000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (15099775399/5000000000) (33296688967/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (3139162213/5000000000) (1896863771/2000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (34658710519/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (18791156851/2500000000) := iadd (34658710519/10000000000) (18791156851/2500000000) (iadd (28380386093/10000000000) (65680308549/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (39672864791/10000000000) (9017010279/1250000000) hT hS11 (by norm_num)
  have f2 := imul_py (-839692973/5000000000) (-139008289/2000000000) hM hI11 (by norm_num)
  have f3 := icmul (1924616639/1000000000) (10908982711/5000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (9274970407/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (13642325447/2500000000) := isub (9274970407/5000000000) (13642325447/2500000000) (isub (10091976559/2500000000) (36907734089/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-59276993/2000000000) (-178361489/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (23756986637/10000000000) (13518073569/5000000000) hT hi11 (by norm_num)
  have hY := iadd (2932575209/1250000000) (26857785649/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (7749806713/10000000000) (2350534847/2000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-34090571/500000000) (-54676609/1000000000) hM hi11 (by norm_num)
  have hYI := isub (8296572803/10000000000) (2486897131/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-121/512) (-105/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1860366554261/10000000000) (-922852783203/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4345/1024) (51115722657/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-32080562887/2000000000) (-105344894007/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (1856014581/2500000000) (10138555177/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-152978756111/10000000000) (-9520633883/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2421814597/10000000000) (4407252839/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-368994665029/10000000000) (-80733537359/2500000000) hw hi11 (by norm_num)
  have hZI := isub (325355964033/10000000000) (93350479467/2500000000) g3 g4 (by norm_num)
  have hPR2 : (20070887723/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (31356533213/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2959503179/2000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (13312454449/2500000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20070887723/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2959503179/2000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (21/32) (11/16) (6979/512) (3477813/16777216) (20070887723/10000000000) (2959503179/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (6979/512) ≤ t) (h4 : t ≤ (13985/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6979/512) ≤ t ∧ t ≤ (13985/1024) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp99 rp100 h1 h2
  have hx2r : (2418737086560679353/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (969366332014326349/102400000000000000) := imul_nn (2418737086560679353/256000000000000000) (969366332014326349/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3318749/1048576) (3338275/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6501/2048) (9763/1048576) (by norm_num) hx2
  have hc2r : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4995583383/5000000000) := cos_encl2 _ (6501/2048) (isub (-9997692533/10000000000) (-4995583383/5000000000) (imul_py (-4997323129/5000000000) (-9994213041/10000000000) pt163.1 hd2.1 (by norm_num)) (imul_nx (-121851/400000000) (121851/400000000) pt163.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234107567/10000000000) := sin_encl2 _ (6501/2048) (iadd (-52529563/1250000000) (-234107567/10000000000) (imul_py (-327179127/10000000000) (-20447809/625000000) pt163.2 hd2.1 (by norm_num)) (imul_nx (-93057377/10000000000) (93057377/10000000000) pt163.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4995583383/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-234107567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6482702959/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-253585947/400000000) := imul_px (-6482702959/10000000000) (-253585947/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-272489719/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-148547187/10000000000) := imul_px (-272489719/10000000000) (-148547187/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3517297041/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (146414053/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-272489719/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-148547187/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp102 rp103 h1 h2
  have hx3r : (3833607581304117631/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3072818571407190203/204800000000000000) := imul_nn (3833607581304117631/256000000000000000) (3072818571407190203/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (631415/262144) (639113/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (4963/2048) (3849/262144) (by norm_num) hx3
  have hc3r : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3716065983/5000000000) := cos_encl2 _ (4963/2048) (isub (-1906547359/2500000000) (-3716065983/5000000000) (imul_py (-1505913303/2000000000) (-7528754887/10000000000) pt164.1 hd3.1 (by norm_num)) (imul_px (-96622921/10000000000) (96622921/10000000000) pt164.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6691256079/10000000000) := sin_encl2 _ (4963/2048) (iadd (6469436947/10000000000) (6691256079/10000000000) (imul_nn (6579991839/10000000000) (6580701187/10000000000) pt164.2 hd3.1 (by norm_num)) (imul_nx (-27638723/2500000000) (27638723/2500000000) pt164.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3716065983/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6691256079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-959504283/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3614119017/10000000000) := imul_px (-959504283/2500000000) (-3614119017/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (3145976849/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (210468443/625000000) := imul_nn (3145976849/10000000000) (210468443/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-320720091/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (11558077/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (287348713/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3218947901/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp105 rp106 h1 h2
  have hx4r : (4837474173124603941/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (193873266402741083/10240000000000000) := imul_nn (4837474173124603941/256000000000000000) (193873266402741083/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (48757/1048576) (87435/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (133/2048) (19339/1048576) (by norm_num) hx4
  have hc4r : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497722319/2500000000) := cos_encl2 _ (133/2048) (isub (2491313631/2500000000) (2497722319/2500000000) (imul_nn (9977223321/10000000000) (9978920479/10000000000) pt165.1 hd4.1 (by norm_num)) (imul_px (-11968797/10000000000) (11968797/10000000000) pt165.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (832999993/10000000000) := sin_encl2 _ (133/2048) (iadd (464805011/10000000000) (832999993/10000000000) (imul_nn (162211829/2500000000) (81119711/1250000000) pt165.2 hd4.1 (by norm_num)) (imul_px (-36808461/2000000000) (36808461/2000000000) pt165.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2497722319/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (832999993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (501529413/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (52508163/125000000) := imul_nn (501529413/1250000000) (52508163/125000000) hp4 hc4 (by norm_num)
  have hi4 : (187140937/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (87558371/2500000000) := imul_nn (187140937/10000000000) (87558371/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (3691515213/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1061721337/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3060628067/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (713836277/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp108 rp109 h1 h2
  have hx5r : (11232267190871072493/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (450159784108066703/20480000000000000) := imul_nn (11232267190871072493/512000000000000000) (450159784108066703/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3238489/1048576) (3283367/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6369/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9985889327/10000000000) := cos_encl2 _ (6369/2048) (isub (-2000351089/2000000000) (-9985889327/10000000000) (imul_py (-9994966657/10000000000) (-1998535623/2000000000) pt166.1 hd5.1 (by norm_num)) (imul_px (-1697197/2500000000) (1697197/2500000000) pt166.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (132781939/2500000000) := sin_encl2 _ (6369/2048) (iadd (51640289/5000000000) (132781939/2500000000) (imul_nn (317167847/10000000000) (317240487/10000000000) pt166.2 hd5.1 (by norm_num)) (imul_nx (-213887269/10000000000) (213887269/10000000000) pt166.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9985889327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (132781939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-18289009/50000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-868215383/2500000000) := imul_px (-18289009/50000000) (-868215383/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (17959299/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (194241909/10000000000) := imul_nn (17959299/5000000000) (194241909/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (33713413/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (96752977/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (619309333/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1881711647/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp111 rp112 h1 h2
  have hx6r : (12504689335736077459/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1002310247086671833/40960000000000000) := imul_nn (12504689335736077459/512000000000000000) (1002310247086671833/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5844157/1048576) (5893955/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11463/2048) (24899/1048576) (by norm_num) hx6
  have hc6r : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7888168643/10000000000) := cos_encl2 _ (11463/2048) (isub (3792574983/5000000000) (7888168643/10000000000) (imul_nn (773556857/1000000000) (7737750039/10000000000) pt167.1 hd6.1 (by norm_num)) (imul_nx (-37604651/2500000000) (37604651/2500000000) pt167.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6149082387/10000000000) := sin_encl2 _ (11463/2048) (iadd (-1629585583/2500000000) (-6149082387/10000000000) (imul_py (-6334605303/10000000000) (-791602427/1250000000) pt167.2 hd6.1 (by norm_num)) (imul_px (-183737029/10000000000) (183737029/10000000000) pt167.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7888168643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6149082387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2340465387/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2574138129/10000000000) := imul_nn (2340465387/10000000000) (2574138129/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2127124089/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-948676991/5000000000) := imul_px (-2127124089/10000000000) (-948676991/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (5935447/25000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (669632389/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (60588911/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (29157333/156250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp114 rp115 h1 h2
  have hx7r : (13580506930250511041/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1360677671727550647/51200000000000000) := imul_nn (13580506930250511041/512000000000000000) (1360677671727550647/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (729643/524288) (756693/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2903/2048) (13525/524288) (by norm_num) hx7
  have hc7r : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (111381391/625000000) := cos_encl2 _ (2903/2048) (isub (635854093/5000000000) (111381391/625000000) (imul_nn (1526651147/10000000000) (305431859/2000000000) pt168.1 hd7.1 (by norm_num)) (imul_px (-254942961/10000000000) (254942961/10000000000) pt168.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480524309/2500000000) := sin_encl2 _ (2903/2048) (iadd (1968003389/2000000000) (2480524309/2500000000) (imul_nn (4939706453/5000000000) (395308051/400000000) pt168.2 hd7.1 (by norm_num)) (imul_px (-39395961/10000000000) (39395961/10000000000) pt168.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (111381391/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2480524309/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (70928643/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (528136949/10000000000) := imul_nn (70928643/2000000000) (528136949/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1372050321/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1470237227/5000000000) := imul_nn (1372050321/5000000000) (1470237227/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (545764403/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1938149447/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1856761609/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2403271883/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp117 rp118 h1 h2
  have hx8r : (14512422519377050079/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5816197992080993419/204800000000000000) := imul_nn (14512422519377050079/512000000000000000) (5816197992080993419/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3367849/1048576) (3425367/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3317/1024) (28759/1048576) (by norm_num) hx8
  have hc8r : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2480464623/2500000000) := cos_encl2 _ (3317/1024) (isub (-9979089269/10000000000) (-2480464623/2500000000) (imul_py (-4976172741/5000000000) (-9948602279/10000000000) pt169.1 hd8.1 (by norm_num)) (imul_nx (-26743787/10000000000) (26743787/10000000000) pt169.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-350886381/5000000000) := sin_encl2 _ (3317/1024) (iadd (-1248059891/10000000000) (-350886381/5000000000) (imul_py (-975099701/10000000000) (-121841619/1250000000) pt169.2 hd8.1 (by norm_num)) (imul_nx (-27296019/1000000000) (27296019/1000000000) pt169.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2480464623/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-350886381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1360284863/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1267389183/5000000000) := imul_px (-1360284863/5000000000) (-1267389183/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-170127447/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-179284799/10000000000) := imul_px (-170127447/5000000000) (-179284799/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (8252289/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (83845033/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (843317081/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4627258967/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp120 rp121 h1 h2
  have hx9r : (3833607581305736759/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6145637142811899467/204800000000000000) := imul_nn (3833607581305736759/128000000000000000) (6145637142811899467/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5051121/1048576) (5112079/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9925/2048) (30479/1048576) (by norm_num) hx9
  have hc9r : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (101381731/625000000) := cos_encl2 _ (9925/2048) (isub (261349871/2500000000) (101381731/625000000) (imul_nn (133347181/1000000000) (133403537/1000000000) pt170.1 hd9.1 (by norm_num)) (imul_nx (-144036163/5000000000) (144036163/5000000000) pt170.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493382743/500000000) := sin_encl2 _ (9925/2048) (iadd (-2487348621/2500000000) (-493382743/500000000) (imul_py (-396424721/400000000) (-9906431319/10000000000) pt170.2 hd9.1 (by norm_num)) (imul_px (-38776459/10000000000) (38776459/10000000000) pt170.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (101381731/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-493382743/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (247206783/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (410845381/10000000000) := imul_nn (247206783/10000000000) (410845381/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2519970023/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1166707681/5000000000) := imul_px (-2519970023/10000000000) (-1166707681/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (997887/39062500) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1752365909/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (853298301/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (458768721/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp131 rp132 h1 h2
  have hx10r : (1606974136399891469/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (3220165252553420793/102400000000000000) := imul_nn (1606974136399891469/51200000000000000) (3220165252553420793/102400000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6556947/1048576) (6620909/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12869/2048) (31981/1048576) (by norm_num) hx10
  have hc10r : (2498798319/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000076539/5000000000) := cos_encl2 _ (12869/2048) (isub (2498798319/2500000000) (5000076539/5000000000) (imul_nn (4997673817/5000000000) (7812499/7812500) pt171.1 hd10.1 (by norm_num)) (imul_px (-77179/5000000000) (77179/5000000000) pt171.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-299935909/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (19378471/625000000) := sin_encl2 _ (12869/2048) (iadd (-299935909/10000000000) (19378471/625000000) (imul_nn (1264659/2500000000) (5060991/10000000000) pt171.2 hd10.1 (by norm_num)) (imul_px (-60998909/2000000000) (60998909/2000000000) pt171.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2498798319/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (5000076539/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-299935909/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (19378471/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (441134383/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1185705633/5000000000) := imul_nn (441134383/2000000000) (1185705633/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (-71126051/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (36762897/5000000000) := imul_px (-71126051/10000000000) (36762897/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2461130987/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (164951087/400000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (3128689/40000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2367369399/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1546416441/10000000000) (-52875861/625000000) hM hS10 (by norm_num)
  have e2 := imul_nn (5330839973/5000000000) (404146253/125000000) hT hI10 (by norm_num)
  have e3 := icmul (441134383/200000000) (1185705633/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (6234396531/2000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (13799949781/2500000000) := iadd (6234396531/2000000000) (13799949781/2500000000) (iadd (1823052701/2000000000) (491963851/156250000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (33547330387/10000000000) (56319359173/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-35510541/400000000) (-26887171/1000000000) hM hI10 (by norm_num)
  have f3 := icmul (-71126051/1000000000) (36762897/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (33080944157/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (7239797901/1250000000) := isub (33080944157/10000000000) (7239797901/1250000000) (isub (33816202097/10000000000) (28603561349/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-35571169/400000000) (-18954993/250000000) hM hr10 (by norm_num)
  have u2 := imul_px (-485692297/5000000000) (1004158427/10000000000) hT hi10 (by norm_num)
  have hY := iadd (-1860663819/10000000000) (245958707/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (300652037/100000000) (32386900933/10000000000) hT hr10 (by norm_num)
  have v2 := imul_nx (-27572173/10000000000) (2667227/1000000000) hM hi10 (by norm_num)
  have hYI := isub (3003853143/1000000000) (16207236553/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-63/256) (-55/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-373531862259/2000000000) (-186015171051/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (34077148437/10000000000) (2667427063/625000000) hT h2s (by norm_num)
  have g1 := imul_py (-221449416593/5000000000) (-410288438551/10000000000) hw hr10 (by norm_num)
  have g2 := imul_px (-151778843/5000000000) (313799509/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-55400298859/1250000000) (-204987319521/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (300652037/400000000) (5060453271/5000000000) hwi hr10 (by norm_num)
  have g4 := imul_nx (-13732113379/10000000000) (13283923143/10000000000) hw hi10 (by norm_num)
  have hZI := isub (-2883811109/5000000000) (23853019921/10000000000) g3 g4 (by norm_num)
  have hPR2 : (27355650043/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (52713675709/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3365128817/2000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (2154894633/500000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (27355650043/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3365128817/2000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (5/8) (21/32) (13985/1024) (3978507/16777216) (27355650043/10000000000) (3365128817/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

end RB2_H_c19
end EM

#print axioms EM.RB2_H_c19.tile0
#print axioms EM.RB2_H_c19.tile1
#print axioms EM.RB2_H_c19.tile2
#print axioms EM.RB2_H_c19.tile3
#print axioms EM.RB2_H_c19.tile4
#print axioms EM.RB2_H_c19.tile5
#print axioms EM.RB2_H_c19.tile6
#print axioms EM.RB2_H_c19.tile7
#print axioms EM.RB2_H_c19.tile8
#print axioms EM.RB2_H_c19.tile9
