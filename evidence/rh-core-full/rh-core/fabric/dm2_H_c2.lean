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
namespace RB2_H_c2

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

theorem pt0 : ((-1426890153/2500000000) ≤ Real.cos (4461/2048) ∧ Real.cos (4461/2048) ≤ (-5707560611/10000000000)) ∧ ((8211196737/10000000000) ≤ Real.sin (4461/2048) ∧ Real.sin (4461/2048) ≤ (4105598369/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 6 8 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 5 8 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((3321504167/5000000000) ≤ Real.cos (1729/2048) ∧ Real.cos (1729/2048) ≤ (1328601667/2000000000)) ∧ ((3737326593/5000000000) ≤ Real.sin (1729/2048) ∧ Real.sin (1729/2048) ≤ (7474653187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 6 8 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 5 8 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((-697865341/2000000000) ≤ Real.cos (8921/2048) ∧ Real.cos (8921/2048) ≤ (-218082919/625000000)) ∧ ((-234286949/250000000) ≤ Real.sin (8921/2048) ∧ Real.sin (8921/2048) ≤ (-9371477959/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 6 8 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 5 8 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((1397890083/2000000000) ≤ Real.cos (51/64) ∧ Real.cos (51/64) ≤ (436840651/625000000)) ∧ ((893969229/1250000000) ≤ Real.sin (51/64) ∧ Real.sin (51/64) ≤ (7151753833/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 6 8 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 5 8 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((-318211883/625000000) ≤ Real.cos (4311/2048) ∧ Real.cos (4311/2048) ≤ (-5091390127/10000000000)) ∧ ((67240961/78125000) ≤ Real.sin (4311/2048) ∧ Real.sin (4311/2048) ≤ (8606843009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 2 (by norm_num) (1) 4 4 (4194303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((2:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (9975795/16777216) :=
  rpow_hi 2 (by norm_num) (3/4) 3 4 (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((233176083/312500000) ≤ Real.cos (373/512) ∧ Real.cos (373/512) ≤ (7461634657/10000000000)) ∧ ((416101739/625000000) ≤ Real.sin (373/512) ∧ Real.sin (373/512) ≤ (266305113/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 3 (by norm_num) (1) 4 4 (5592403/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((3:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (3680011/8388608) :=
  rpow_hi 3 (by norm_num) (3/4) 3 4 (3680011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-963109863/2000000000) ≤ Real.cos (4311/1024) ∧ Real.cos (4311/1024) ≤ (-2407774657/5000000000)) ∧ ((-1752831821/2000000000) ≤ Real.sin (4311/1024) ∧ Real.sin (4311/1024) ≤ (-68469993/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 4 (by norm_num) (1) 4 4 (2097151/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((4:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 4 (by norm_num) (3/4) 3 4 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((8098188053/10000000000) ≤ Real.cos (321/512) ∧ Real.cos (321/512) ≤ (4049094027/5000000000)) ∧ ((2933400341/5000000000) ≤ Real.sin (321/512) ∧ Real.sin (321/512) ≤ (5866800683/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 5 (by norm_num) (1) 4 4 (3355441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((5:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (627195/2097152) :=
  rpow_hi 5 (by norm_num) (3/4) 3 4 (627195/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((-9529125053/10000000000) ≤ Real.cos (5803/2048) ∧ Real.cos (5803/2048) ≤ (-2382281263/2500000000)) ∧ ((3032453749/10000000000) ≤ Real.sin (5803/2048) ∧ Real.sin (5803/2048) ≤ (2425963/8000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-((1):ℝ)) :=
  rpow_lo 6 (by norm_num) (1) 4 4 (349525/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((6:ℕ)):ℝ)^(-((3/4):ℝ)) ≤ (547037/2097152) :=
  rpow_hi 6 (by norm_num) (3/4) 3 4 (547037/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-164244131/250000000) ≤ Real.cos (4685/2048) ∧ Real.cos (4685/2048) ≤ (-6569765239/10000000000)) ∧ ((3769555169/5000000000) ≤ Real.sin (4685/2048) ∧ Real.sin (4685/2048) ≤ (7539110339/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 5 8 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 4 8 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((210005041/400000000) ≤ Real.cos (2085/2048) ∧ Real.cos (2085/2048) ≤ (2625063013/5000000000)) ∧ ((340437781/400000000) ≤ Real.sin (2085/2048) ∧ Real.sin (2085/2048) ≤ (4255472263/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 5 8 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 4 8 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-340699961/2500000000) ≤ Real.cos (9371/2048) ∧ Real.cos (9371/2048) ≤ (-1362799843/10000000000)) ∧ ((-9906703619/10000000000) ≤ Real.sin (9371/2048) ∧ Real.sin (9371/2048) ≤ (-4953351809/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 5 8 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 4 8 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((39683641/80000000) ≤ Real.cos (1077/1024) ∧ Real.cos (1077/1024) ≤ (2480227563/5000000000)) ∧ ((271342663/312500000) ≤ Real.sin (1077/1024) ∧ Real.sin (1077/1024) ≤ (8682965217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 5 8 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 4 8 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9864905817/10000000000) ≤ Real.cos (6771/2048) ∧ Real.cos (6771/2048) ≤ (-1233113227/1250000000)) ∧ ((-819089927/5000000000) ≤ Real.sin (6771/2048) ∧ Real.sin (6771/2048) ≤ (-1638179853/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 5 8 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 4 8 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((-710383901/1000000000) ≤ Real.cos (4835/2048) ∧ Real.cos (4835/2048) ≤ (-7103839009/10000000000)) ∧ ((281525761/400000000) ≤ Real.sin (4835/2048) ∧ Real.sin (4835/2048) ≤ (3519072013/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt43 : ((1056968587/2500000000) ≤ Real.cos (2323/2048) ∧ Real.cos (2323/2048) ≤ (4227874349/10000000000)) ∧ ((906228881/1000000000) ≤ Real.sin (2323/2048) ∧ Real.sin (2323/2048) ≤ (9062288811/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt44 : ((46452867/5000000000) ≤ Real.cos (4835/1024) ∧ Real.cos (4835/1024) ≤ (18581147/2000000000)) ∧ ((-9999568417/10000000000) ≤ Real.sin (4835/1024) ∧ Real.sin (4835/1024) ≤ (-312486513/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt45 : ((1712633269/5000000000) ≤ Real.cos (2501/2048) ∧ Real.cos (2501/2048) ≤ (3425266539/10000000000)) ∧ ((4697540557/5000000000) ≤ Real.sin (2501/2048) ∧ Real.sin (2501/2048) ≤ (1879016223/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt46 : ((-9381583259/10000000000) ≤ Real.cos (3579/1024) ∧ Real.cos (3579/1024) ≤ (-4690791629/5000000000)) ∧ ((-1731032609/5000000000) ≤ Real.sin (3579/1024) ∧ Real.sin (3579/1024) ≤ (-3462065217/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt47 : ((-6841389121/10000000000) ≤ Real.cos (595/256) ∧ Real.cos (595/256) ≤ (-21379341/31250000)) ∧ ((7293517319/10000000000) ≤ Real.sin (595/256) ∧ Real.sin (595/256) ≤ (182337933/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt48 : ((4747011471/10000000000) ≤ Real.cos (551/512) ∧ Real.cos (551/512) ≤ (296688217/625000000)) ∧ ((176029409/200000000) ≤ Real.sin (551/512) ∧ Real.sin (551/512) ≤ (8801470451/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt49 : ((-31953949/500000000) ≤ Real.cos (595/128) ∧ Real.cos (595/128) ≤ (-639078979/10000000000)) ∧ ((-997955801/1000000000) ≤ Real.sin (595/128) ∧ Real.sin (595/128) ≤ (-9979558009/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt50 : ((4210166513/10000000000) ≤ Real.cos (2327/2048) ∧ Real.cos (2327/2048) ≤ (2105083257/5000000000)) ∧ ((9070529087/10000000000) ≤ Real.sin (2327/2048) ∧ Real.sin (2327/2048) ≤ (141727017/156250000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt51 : ((-9666982981/10000000000) ≤ Real.cos (1741/512) ∧ Real.cos (1741/512) ≤ (-483349149/500000000)) ∧ ((-2559187381/10000000000) ≤ Real.sin (1741/512) ∧ Real.sin (1741/512) ≤ (-127959369/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 6 8 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 5 8 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-151996437/200000000) ≤ Real.cos (4985/2048) ∧ Real.cos (4985/2048) ≤ (-7599821849/10000000000)) ∧ ((6499439041/10000000000) ≤ Real.sin (4985/2048) ∧ Real.sin (4985/2048) ≤ (3249719521/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((3153223623/10000000000) ≤ Real.cos (5/4) ∧ Real.cos (5/4) ≤ (394152953/1250000000)) ∧ ((9489846193/10000000000) ≤ Real.sin (5/4) ∧ Real.sin (5/4) ≤ (4744923097/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((773317277/5000000000) ≤ Real.cos (9969/2048) ∧ Real.cos (9969/2048) ≤ (309326911/2000000000)) ∧ ((-4939836069/5000000000) ≤ Real.sin (9969/2048) ∧ Real.sin (9969/2048) ≤ (-9879672137/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((1787177307/10000000000) ≤ Real.cos (2849/2048) ∧ Real.cos (2849/2048) ≤ (446794327/2500000000)) ∧ ((78712031/80000000) ≤ Real.sin (2849/2048) ∧ Real.sin (2849/2048) ≤ (2459750969/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((-1712852293/2000000000) ≤ Real.cos (7545/2048) ∧ Real.cos (7545/2048) ≤ (-1070532683/1250000000)) ∧ ((-5162695573/10000000000) ≤ Real.sin (7545/2048) ∧ Real.sin (7545/2048) ≤ (-1290673893/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((3948039139/5000000000) ≤ Real.cos (11515/2048) ∧ Real.cos (11515/2048) ≤ (7896078279/10000000000)) ∧ ((-6136118303/10000000000) ≤ Real.sin (11515/2048) ∧ Real.sin (11515/2048) ≤ (-3068059151/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 7 (by norm_num) (5/8) 5 8 (2486013/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 4 8 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((-1006519979/1250000000) ≤ Real.cos (2567/1024) ∧ Real.cos (2567/1024) ≤ (-8052159831/10000000000)) ∧ ((2964908179/5000000000) ≤ Real.sin (2567/1024) ∧ Real.sin (2567/1024) ≤ (5929816359/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 9 16 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 8 16 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((2036392873/10000000000) ≤ Real.cos (2797/2048) ∧ Real.cos (2797/2048) ≤ (1018196437/5000000000)) ∧ ((9790459849/10000000000) ≤ Real.sin (2797/2048) ∧ Real.sin (2797/2048) ≤ (195809197/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 9 16 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 8 16 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((2972118111/10000000000) ≤ Real.cos (10269/2048) ∧ Real.cos (10269/2048) ≤ (92878691/312500000)) ∧ ((-9548115727/10000000000) ≤ Real.sin (10269/2048) ∧ Real.sin (10269/2048) ≤ (-4774057863/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 9 16 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 8 16 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((102492723/10000000000) ≤ Real.cos (799/512) ∧ Real.cos (799/512) ≤ (25623181/2500000000)) ∧ ((2499868687/2500000000) ≤ Real.sin (799/512) ∧ Real.sin (799/512) ≤ (9999474749/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 9 16 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 8 16 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((-7442038387/10000000000) ≤ Real.cos (1983/512) ∧ Real.cos (1983/512) ≤ (-3721019193/5000000000)) ∧ ((-6679525781/10000000000) ≤ Real.sin (1983/512) ∧ Real.sin (1983/512) ≤ (-333976289/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 9 16 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 8 16 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 2 (by norm_num) (5/8) 10 16 (2719669/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((2:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (11360321/16777216) :=
  rpow_hi 2 (by norm_num) (9/16) 9 16 (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 3 (by norm_num) (5/8) 10 16 (8443431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((3:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (4521779/8388608) :=
  rpow_hi 3 (by norm_num) (9/16) 9 16 (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 4 (by norm_num) (5/8) 10 16 (1763487/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((4:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (3846195/8388608) :=
  rpow_hi 4 (by norm_num) (9/16) 9 16 (3846195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 5 (by norm_num) (5/8) 10 16 (6135691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((5:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6784993/16777216) :=
  rpow_hi 5 (by norm_num) (9/16) 9 16 (6784993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-((5/8):ℝ)) :=
  rpow_lo 6 (by norm_num) (5/8) 10 16 (5474887/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((6:ℕ)):ℝ)^(-((9/16):ℝ)) ≤ (6123645/16777216) :=
  rpow_hi 6 (by norm_num) (9/16) 9 16 (6123645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1549/128) ≤ t) (h4 : t ≤ (197/16)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1549/128) ≤ t ∧ t ≤ (197/16) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (536842491342956343/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (68274997285242149/8000000000000000) := imul_nn (536842491342956343/64000000000000000) (68274997285242149/8000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2207229/1048576) (2360835/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4461/2048) (76803/1048576) (by norm_num) hx2
  have hc2r : (-1577247529/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-63635263/125000000) := cos_encl2 _ (4461/2048) (isub (-1577247529/2500000000) (-63635263/125000000) (imul_py (-1426890153/2500000000) (-355765659/625000000) pt0.1 hd2.1 (by norm_num)) (imul_px (-1174667/19531250) (1174667/19531250) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1942780079/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (2157311823/2500000000) := sin_encl2 _ (4461/2048) (iadd (1942780079/2500000000) (2157311823/2500000000) (imul_nn (818917087/1000000000) (4105598369/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-209025277/5000000000) (209025277/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1577247529/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-63635263/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1942780079/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (2157311823/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-2045437423/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3027019597/10000000000) := imul_px (-2045437423/5000000000) (-3027019597/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (4620734711/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (559537581/1000000000) := imul_nn (4620734711/10000000000) (559537581/1000000000) hp2 hs2 (by norm_num)
  have hS2 : (2954562577/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (6972980403/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4620734711/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (559537581/1000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (850875217572729361/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (216426620867792803/16000000000000000) := imul_nn (850875217572729361/64000000000000000) (216426620867792803/16000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (23861/32768) (31467/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (1729/2048) (3803/32768) (by norm_num) hx3
  have hc3r : (2865386643/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (938813031/1250000000) := cos_encl2 _ (1729/2048) (isub (2865386643/5000000000) (938813031/1250000000) (imul_nn (6598269199/10000000000) (1328601667/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-867495913/10000000000) (867495913/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (665333653/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (8245629771/10000000000) := sin_encl2 _ (1729/2048) (iadd (665333653/1000000000) (8245629771/10000000000) (imul_nn (3712156557/5000000000) (7474653187/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_px (-96372073/1250000000) (96372073/1250000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2865386643/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (938813031/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (665333653/1000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (8245629771/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2514039803/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1889898239/5000000000) := imul_nn (2514039803/10000000000) (1889898239/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1459380089/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (4149761633/10000000000) := imul_nn (1459380089/5000000000) (4149761633/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (8423164957/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (10752776881/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7539494889/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9745137443/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1073684982686632971/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (13654999457039683/800000000000000) := imul_nn (1073684982686632971/64000000000000000) (13654999457039683/800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (4414015/1048576) (4721089/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (8921/2048) (153537/1048576) (by norm_num) hx4
  have hc4r : (-972307749/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2079708953/10000000000) := cos_encl2 _ (8921/2048) (isub (-972307749/2000000000) (-2079708953/10000000000) (imul_py (-697865341/2000000000) (-3451920993/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_nx (-34305301/250000000) (34305301/250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-4941200079/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8760093171/10000000000) := sin_encl2 _ (8921/2048) (iadd (-4941200079/5000000000) (-8760093171/10000000000) (imul_py (-234286949/250000000) (-9271015369/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_nx (-255461099/5000000000) (255461099/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-972307749/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-2079708953/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-4941200079/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-8760093171/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-2044026007/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-735287829/10000000000) := imul_px (-2044026007/10000000000) (-735287829/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-519379871/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-774289821/2500000000) := imul_px (-519379871/1250000000) (-774289821/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (127582779/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2504372263/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3384455921/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6647978159/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (2493019326358975683/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (31705926874969303/1600000000000000) := imul_nn (2493019326358975683/128000000000000000) (31705926874969303/1600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (657559/1048576) (1013609/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (51/64) (178025/1048576) (by norm_num) hx5
  have hc5r : (2837253543/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (164073199/200000000) := cos_encl2 _ (51/64) (isub (2837253543/5000000000) (164073199/200000000) (imul_nn (344435831/500000000) (436840651/625000000) pt9.1 hd5.1 (by norm_num)) (imul_px (-607104767/5000000000) (607104767/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (5862026871/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8338407839/10000000000) := sin_encl2 _ (51/64) (iadd (5862026871/10000000000) (8338407839/10000000000) (imul_nn (7048680877/10000000000) (7151753833/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_px (-593327003/5000000000) (593327003/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2837253543/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (164073199/200000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (5862026871/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (8338407839/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (169707247/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3000209543/10000000000) := imul_nn (169707247/1000000000) (3000209543/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (876576967/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3049488999/10000000000) := imul_nn (876576967/5000000000) (3049488999/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (403810571/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (2603539719/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1027521971/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4848733579/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-2440818487/5000000000) (-403810571/2000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (1554327669/250000000) (119400064383/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (169707247/200000000) (3000209543/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (8222104017/1250000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (132382059243/10000000000) := iadd (8222104017/1250000000) (132382059243/10000000000) (iadd (28645734893/5000000000) (14672626441/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (48867388631/5000000000) (160280413951/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-727310037/2000000000) (-1284402463/10000000000) hM hI5 (by norm_num)
  have f3 := icmul (876576967/1000000000) (3049488999/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (8377173473/1000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (77575597233/5000000000) := isub (8377173473/1000000000) (77575597233/5000000000) (isub (3960767189/400000000) (20489620517/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1125078579/10000000000) (-424268117/10000000000) hM hr5 (by norm_num)
  have u2 := imul_nn (1325993869/625000000) (37546833301/10000000000) hT hi5 (by norm_num)
  have hY := iadd (803632933/400000000) (580040081/156250000) u1 u2 (by norm_num)
  have v1 := imul_nn (10268614281/5000000000) (36940079999/10000000000) hT hr5 (by norm_num)
  have v2 := imul_py (-9148467/80000000) (-438288483/10000000000) hM hi5 (by norm_num)
  have hYI := isub (4195103409/2000000000) (19041819187/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-38881/256) (-733020324707/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1549/512) (197/32) hT h2s (by norm_num)
  have g1 := imul_py (-56958567989/1250000000) (-124398861301/5000000000) hw hr5 (by norm_num)
  have g2 := imul_nn (1325993869/2500000000) (18773416651/10000000000) hwi hi5 (by norm_num)
  have hZ := iadd (-112591142109/2500000000) (-230024305951/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (256715357/500000000) (461751/250000) hwi hr5 (by norm_num)
  have g4 := imul_py (-46315305379/1000000000) (-32127436649/1250000000) hw hi5 (by norm_num)
  have hZI := isub (65538450083/2500000000) (48162309379/1000000000) g3 g4 (by norm_num)
  have hPR2 : (39709473403/10000000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (118502909149/10000000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (17274786387/2500000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (38172621877/2500000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (39709473403/10000000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (17274786387/2500000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (5/8) (3/4) (197/16) (383481/1048576) (39709473403/10000000000) (17274786387/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (761/64) ≤ t) (h4 : t ≤ (197/16)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (761/64) ≤ t ∧ t ≤ (197/16) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_mid 2 (by norm_num) rp13 rp14 h1 h2
  have hx2r : (263742502202704827/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (68274997285242149/8000000000000000) := imul_nn (263742502202704827/32000000000000000) (68274997285242149/8000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (513479/262144) (590137/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (4311/2048) (38329/262144) (by norm_num) hx2
  have hc2r : (-39686419/62500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-755706067/2000000000) := cos_encl2 _ (4311/2048) (isub (-39686419/62500000) (-755706067/2000000000) (imul_py (-318211883/625000000) (-5036967247/10000000000) pt12.1 hd2.1 (by norm_num)) (imul_px (-78652307/625000000) (78652307/625000000) pt12.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (485650789/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (467563657/500000000) := sin_encl2 _ (4311/2048) (iadd (485650789/625000000) (467563657/500000000) (imul_nn (1702968551/2000000000) (8606843009/10000000000) pt12.2 hd2.1 (by norm_num)) (imul_nx (-744430131/10000000000) (744430131/10000000000) pt12.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-39686419/62500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-755706067/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (485650789/625000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (467563657/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3775630763/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1889264717/10000000000) := imul_px (-3775630763/10000000000) (-1889264717/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (777041077/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (5560301771/10000000000) := imul_nn (777041077/2000000000) (5560301771/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (6224369237/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (8110735283/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (777041077/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (5560301771/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (5592403/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (3680011/8388608) := rpow_mid 3 (by norm_num) rp16 rp17 h1 h2
  have hx3r : (418021975837861229/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (216426620867792803/16000000000000000) := imul_nn (418021975837861229/32000000000000000) (216426620867792803/16000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (16277/32768) (31467/32768) hx3r (by norm_num)
  have hd3 := dtrig _ (373/512) (7595/32768) (by norm_num) hx3
  have hc3r : (5718094391/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9004746331/10000000000) := cos_encl2 _ (373/512) (isub (5718094391/10000000000) (9004746331/10000000000) (imul_nn (1452241213/2000000000) (7461634657/10000000000) pt15.1 hd3.1 (by norm_num)) (imul_px (-771555837/5000000000) (771555837/5000000000) pt15.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4749330649/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2096773253/2500000000) := sin_encl2 _ (373/512) (iadd (4749330649/10000000000) (2096773253/2500000000) (imul_nn (1619698959/2500000000) (266305113/400000000) pt15.2 hd3.1 (by norm_num)) (imul_px (-1729465187/10000000000) (1729465187/10000000000) pt15.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (5718094391/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (9004746331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4749330649/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2096773253/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (476507667/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (3950305647/10000000000) := imul_nn (476507667/2500000000) (3950305647/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (316621911/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (919836597/2500000000) := imul_nn (316621911/2000000000) (919836597/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (1626079981/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1206104093/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (273415747/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9239648159/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2097151/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 4 (by norm_num) rp19 rp20 h1 h2
  have hx4r : (527485004405763519/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (13654999457039683/800000000000000) := imul_nn (527485004405763519/32000000000000000) (13654999457039683/800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (513479/131072) (590137/131072) hx4r (by norm_num)
  have hd4 := dtrig _ (4311/1024) (38329/131072) (by norm_num) hx4
  have hc4r : (-3689213311/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1023387279/5000000000) := cos_encl2 _ (4311/1024) (isub (-3689213311/5000000000) (-1023387279/5000000000) (imul_py (-963109863/2000000000) (-921930373/2000000000) pt18.1 hd4.1 (by norm_num)) (imul_nx (-2562877307/10000000000) (2562877307/10000000000) pt18.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-635772253/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6981234819/10000000000) := sin_encl2 _ (4311/1024) (iadd (-635772253/625000000) (-6981234819/10000000000) (imul_py (-1752831821/2000000000) (-4194715881/5000000000) pt18.2 hd4.1 (by norm_num)) (imul_nx (-1408196943/10000000000) (1408196943/10000000000) pt18.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-3689213311/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-1023387279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-635772253/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-6981234819/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-521733761/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-102338679/2000000000) := imul_px (-521733761/2000000000) (-102338679/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (-1798236213/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-54540871/312500000) := imul_px (-1798236213/5000000000) (-54540871/312500000) hp4 hs4 (by norm_num)
  have hS4 : (55217311/100000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2309869507/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (935921257/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (7494340287/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3355441/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (627195/2097152) := rpow_mid 5 (by norm_num) rp22 rp23 h1 h2
  have hx5r : (1224782251361640087/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (31705926874969303/1600000000000000) := imul_nn (1224782251361640087/64000000000000000) (31705926874969303/1600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (301207/1048576) (1013609/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (321/512) (356201/1048576) (by norm_num) hx5
  have hc5r : (5637988437/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (157674043/156250000) := cos_encl2 _ (321/512) (isub (5637988437/10000000000) (157674043/156250000) (imul_nn (1526187827/2000000000) (4049094027/5000000000) pt21.1 hd5.1 (by norm_num)) (imul_px (-996475349/5000000000) (996475349/5000000000) pt21.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (2777345841/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4308876551/5000000000) := sin_encl2 _ (321/512) (iadd (2777345841/10000000000) (4308876551/5000000000) (imul_nn (276414913/500000000) (5866800683/10000000000) pt21.2 hd5.1 (by norm_num)) (imul_px (-2750952419/10000000000) (2750952419/10000000000) pt21.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (5637988437/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (157674043/156250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (2777345841/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4308876551/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (281899237/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (3017955671/10000000000) := imul_nn (281899237/2500000000) (3017955671/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (138867201/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2577310399/10000000000) := imul_nn (138867201/2500000000) (2577310399/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (415583003/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (7283651603/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1213655659/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5035825343/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (349525/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (547037/2097152) := rpow_mid 6 (by norm_num) rp25 rp26 h1 h2
  have hx6r : (1363528956081839081/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (70595323087620433/3200000000000000) := imul_nn (1363528956081839081/64000000000000000) (70595323087620433/3200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (40231/16384) (52617/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (5803/2048) (6193/16384) (by norm_num) hx6
  have hc6r : (-5337682219/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7702139331/10000000000) := cos_encl2 _ (5803/2048) (isub (-5337682219/5000000000) (-7702139331/10000000000) (imul_py (-9529125053/10000000000) (-2212094679/2500000000) pt24.1 hd6.1 (by norm_num)) (imul_px (-229247877/2000000000) (229247877/2000000000) pt24.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-196525261/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (829296827/1250000000) := sin_encl2 _ (5803/2048) (iadd (-196525261/2500000000) (829296827/1250000000) (imul_nn (1407909911/5000000000) (2425963/8000000) pt24.2 hd6.1 (by norm_num)) (imul_nx (-1800960433/5000000000) (1800960433/5000000000) pt24.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-5337682219/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-7702139331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-196525261/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (829296827/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-2784642857/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-160461083/1250000000) := imul_px (-2784642857/10000000000) (-160461083/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-102526273/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (216320061/1250000000) := imul_px (-102526273/5000000000) (216320061/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (3864685191/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (6641807271/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (555564693/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (5901105587/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-830225909/2500000000) (0) hM hS6 (by norm_num)
  have e2 := imul_nn (2642404571/1000000000) (3632868127/250000000) hT hI6 (by norm_num)
  have e3 := icmul (-8353928571/5000000000) (-481383249/625000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (1598821233/2500000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (17201574137/1250000000) := iadd (1598821233/2500000000) (17201574137/1250000000) (iadd (11551571037/5000000000) (3632868127/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (45953522349/10000000000) (163554504049/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-1475276397/5000000000) (0) hM hI6 (by norm_num)
  have f3 := icmul (-307578819/2500000000) (648960183/625000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (35570159421/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (167735372119/10000000000) := isub (35570159421/10000000000) (167735372119/10000000000) (isub (45953522349/10000000000) (166505056843/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (3/4) ≤ σ ∧ σ ≤ (1) := ⟨h1, h2⟩
  have h2s : (1/2) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (0) (139232143/2000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-2524709473/10000000000) (21307526009/10000000000) hT hi6 (by norm_num)
  have hY := iadd (-2524709473/10000000000) (5500921681/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-34285915177/10000000000) (-381596513/250000000) hT hr6 (by norm_num)
  have v2 := imul_nx (-216320061/5000000000) (51263137/10000000000) hM hi6 (by norm_num)
  have hYI := isub (-17168589157/5000000000) (-7415610199/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1/4) (0) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-38873/256) (-706934814453/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (761/128) (197/16) hT h2s (by norm_num)
  have g1 := imul_nx (362993683/20000000) (422841491329/10000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-2524709473/10000000000) (21307526009/10000000000) hwi hi6 (by norm_num)
  have hZ := iadd (178972132027/10000000000) (222074508669/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-34285915177/10000000000) (-381596513/500000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (-131390777051/5000000000) (31136748519/10000000000) hw hi6 (by norm_num)
  have hZI := isub (-4088916481/625000000) (127574811921/5000000000) g3 g4 (by norm_num)
  have hPR2 : (-678667/3200000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (29008736837/2000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (42077121513/10000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (47111926513/2500000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (0)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_zero
  have hdI : (42077121513/10000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (3/4) (1) (197/16) (547037/2097152) (0) (42077121513/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (197/16) ≤ t) (h4 : t ≤ (3179/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (197/16) ≤ t ∧ t ≤ (3179/256) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2r : (68274997285062879/8000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1101757443501445643/128000000000000000) := imul_nn (68274997285062879/8000000000000000) (1101757443501445643/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1180119/524288) (1218601/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (4685/2048) (19241/524288) (by norm_num) hx2
  have hc2r : (-273857811/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3144330499/5000000000) := cos_encl2 _ (4685/2048) (isub (-273857811/400000000) (-3144330499/5000000000) (imul_py (-164244131/250000000) (-6565341033/10000000000) pt27.1 hd2.1 (by norm_num)) (imul_px (-55336007/2000000000) (55336007/2000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (7292927603/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1945054023/2500000000) := sin_encl2 _ (4685/2048) (iadd (7292927603/10000000000) (1945054023/2500000000) (imul_nn (1883508339/2500000000) (7539110339/10000000000) pt27.2 hd2.1 (by norm_num)) (imul_nx (-241105753/10000000000) (241105753/10000000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-273857811/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3144330499/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (7292927603/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1945054023/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-4841169023/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-815538233/2000000000) := imul_px (-4841169023/10000000000) (-815538233/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (2364438667/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1100288971/2000000000) := imul_nn (2364438667/5000000000) (1100288971/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (5158830977/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1184461767/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (2364438667/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1100288971/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp31 rp32 h1 h2
  have hx3r : (108213310433717033/8000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3492488465678747821/256000000000000000) := imul_nn (108213310433717033/8000000000000000) (3492488465678747821/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1006599/1048576) (1128441/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2085/2048) (60921/1048576) (by norm_num) hx3
  have hc3r : (4746789599/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (5744601631/10000000000) := cos_encl2 _ (2085/2048) (isub (4746789599/10000000000) (5744601631/10000000000) (imul_nn (1310316301/2500000000) (2625063013/5000000000) pt30.1 hd3.1 (by norm_num)) (imul_px (-98895121/2000000000) (98895121/2000000000) pt30.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (8191554321/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (550998157/625000000) := sin_encl2 _ (2085/2048) (iadd (8191554321/10000000000) (550998157/625000000) (imul_nn (8496580307/10000000000) (4255472263/5000000000) pt30.2 hd3.1 (by norm_num)) (imul_px (-152512993/5000000000) (152512993/5000000000) pt30.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (4746789599/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (5744601631/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (8191554321/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (550998157/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2388905909/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1658324133/5000000000) := imul_nn (2388905909/10000000000) (1658324133/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (4122544747/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2544952217/5000000000) := imul_nn (4122544747/10000000000) (2544952217/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (3773868443/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (9238957101/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8851422081/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10591349289/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4r : (136549994570217363/8000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (220351488700147981/12800000000000000) := imul_nn (136549994570217363/8000000000000000) (220351488700147981/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1180271/262144) (1218705/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (9371/2048) (19217/262144) (by norm_num) hx4
  have hc4r : (-2089030937/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7911337/125000000) := cos_encl2 _ (9371/2048) (isub (-2089030937/10000000000) (-7911337/125000000) (imul_py (-340699961/2500000000) (-1359138053/10000000000) pt33.1 hd4.1 (by norm_num)) (imul_nx (-726231093/10000000000) (726231093/10000000000) pt33.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-10006606439/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9780181873/10000000000) := sin_encl2 _ (9371/2048) (iadd (-10006606439/10000000000) (-9780181873/10000000000) (imul_py (-9906703619/10000000000) (-9880084693/10000000000) pt33.2 hd4.1 (by norm_num)) (imul_nx (-4995141/500000000) (4995141/500000000) pt33.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-2089030937/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (-7911337/125000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-10006606439/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9780181873/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-522257859/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (-133052253/5000000000) := imul_px (-522257859/5000000000) (-133052253/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-5003304413/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-4112058541/10000000000) := imul_px (-5003304413/10000000000) (-4112058541/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (406451323/625000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1794570519/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (962029417/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1619822687/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5r : (317059268749333899/16000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (511640312363083321/25600000000000000) := imul_nn (317059268749333899/16000000000000000) (511640312363083321/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (506801/524288) (596047/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (1077/1024) (44623/524288) (by norm_num) hx5
  have hc5r : (4203467167/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2849738173/5000000000) := cos_encl2 _ (1077/1024) (isub (4203467167/10000000000) (2849738173/5000000000) (imul_nn (4942488387/10000000000) (2480227563/5000000000) pt36.1 hd5.1 (by norm_num)) (imul_px (-36951061/500000000) (36951061/500000000) pt36.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (1028665401/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9105157579/10000000000) := sin_encl2 _ (1077/1024) (iadd (1028665401/1250000000) (9105157579/10000000000) (imul_nn (865151557/1000000000) (8682965217/10000000000) pt36.2 hd5.1 (by norm_num)) (imul_px (-211096181/5000000000) (211096181/5000000000) pt36.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (4203467167/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2849738173/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (1028665401/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9105157579/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (1537273863/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1274442149/5000000000) := imul_nn (1537273863/10000000000) (1274442149/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (3009592553/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (2035975919/5000000000) := imul_nn (3009592553/10000000000) (2035975919/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (8040495031/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (11521736893/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6857710221/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5275621293/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp40 rp41 h1 h2
  have hx6r : (352976615437742837/16000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1139200670535763231/51200000000000000) := imul_nn (352976615437742837/16000000000000000) (1139200670535763231/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3367481/1048576) (3566023/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6771/2048) (99271/1048576) (by norm_num) hx6
  have hc6r : (-10019995913/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4832803501/5000000000) := cos_encl2 _ (6771/2048) (isub (-10019995913/10000000000) (-4832803501/5000000000) (imul_py (-9864905817/10000000000) (-4910348549/5000000000) pt39.1 hd6.1 (by norm_num)) (imul_nx (-9693131/625000000) (9693131/625000000) pt39.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2572112221/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5575249/80000000) := sin_encl2 _ (6771/2048) (iadd (-2572112221/10000000000) (-5575249/80000000) (imul_py (-819089927/5000000000) (-407709623/2500000000) pt39.2 hd6.1 (by norm_num)) (imul_nx (-933932367/10000000000) (933932367/10000000000) pt39.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-10019995913/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4832803501/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2572112221/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5575249/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-2045323773/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-3154164917/10000000000) := imul_px (-2045323773/5000000000) (-3154164917/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-525030381/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-113710233/5000000000) := imul_px (-525030381/5000000000) (-113710233/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (789969497/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1045946497/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5807649459/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (258095553/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-1045946497/2500000000) (-740596403/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (71506683963/10000000000) (128200900467/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-6135971319/2500000000) (-9462494751/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (42779012699/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (107794718159/10000000000) := iadd (42779012699/10000000000) (107794718159/10000000000) (iadd (2692915919/400000000) (126719707661/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (48632497159/10000000000) (6494265457/625000000) hT hS6 (by norm_num)
  have f2 := imul_py (-258095553/500000000) (-2177868547/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (-1575091143/2500000000) (-341130699/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (26087444251/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (1802664421/156250000) := isub (26087444251/5000000000) (1802664421/156250000) (isub (25405182853/5000000000) (27267539593/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1182811843/10000000000) (2045323773/10000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-13039621729/10000000000) (-2800114487/10000000000) hT hi6 (by norm_num)
  have hY := iadd (-5928404943/5000000000) (-377395357/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-25398766697/5000000000) (-1941782777/500000000) hT hr6 (by norm_num)
  have v2 := imul_nx (42641337/5000000000) (525030381/10000000000) hM hi6 (by norm_num)
  have hYI := isub (-2052902551/400000000) (-19460469107/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-38629611969/250000000) (-38857/256) hm hsq (by norm_num)
  have hwi := imul_nn (0) (3179/1024) hT h2s (by norm_num)
  have g1 := imul_nx (95751082953/2000000000) (39505031851/625000000) hw hr6 (by norm_num)
  have g2 := imul_px (-3259905433/10000000000) (0) hwi hi6 (by norm_num)
  have hZ := iadd (118873877333/2500000000) (39505031851/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-12699383349/10000000000) (0) hwi hr6 (by norm_num)
  have g4 := imul_nx (17259525483/5000000000) (2028171989/125000000) hw hi6 (by norm_num)
  have hZI := isub (-174953142469/10000000000) (-17259525483/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1555016011/312500000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (122502019069/10000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (17301363213/2500000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (140552373569/10000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1555016011/312500000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (17301363213/2500000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (1/2) (5/8) (3179/256) (856159/2097152) (1555016011/312500000) (17301363213/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3179/256) ≤ t) (h4 : t ≤ (1603/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3179/256) ≤ t ∧ t ≤ (1603/128) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2r : (1101757443498552753/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (555557465219508451/64000000000000000) := imul_nn (1101757443498552753/128000000000000000) (555557465219508451/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1218591/524288) (1256929/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (4835/2048) (19169/524288) (by norm_num) hx2
  have hc2r : (-7361167393/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-547341/800000) := cos_encl2 _ (4835/2048) (isub (-7361167393/10000000000) (-547341/800000) (imul_py (-710383901/1000000000) (-7099090883/10000000000) pt42.1 hd2.1 (by norm_num)) (imul_px (-257328383/10000000000) (257328383/10000000000) pt42.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6773709489/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (3648937173/5000000000) := sin_encl2 _ (4835/2048) (iadd (6773709489/10000000000) (3648937173/5000000000) (imul_nn (7033439809/10000000000) (3519072013/5000000000) pt42.2 hd2.1 (by norm_num)) (imul_nx (-3246629/125000000) (3246629/125000000) pt42.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-7361167393/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-547341/800000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6773709489/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (3648937173/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5205132609/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-443633303/1000000000) := imul_px (-5205132609/10000000000) (-443633303/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (4392206123/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (1032075531/2000000000) := imul_nn (4392206123/10000000000) (1032075531/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (4794867391/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (556366697/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4392206123/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (1032075531/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp31 rp32 h1 h2
  have hx3r : (1746244232836479431/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1761075498736405397/128000000000000000) := imul_nn (1746244232836479431/128000000000000000) (1761075498736405397/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (282109/262144) (312579/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (2323/2048) (15235/262144) (by norm_num) hx3
  have hc3r : (923515529/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2377273299/5000000000) := cos_encl2 _ (2323/2048) (isub (923515529/2500000000) (2377273299/5000000000) (imul_nn (844146873/2000000000) (4227874349/10000000000) pt43.1 hd3.1 (by norm_num)) (imul_px (-526672249/10000000000) (526672249/10000000000) pt43.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (8801273521/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9307999817/10000000000) := sin_encl2 _ (2323/2048) (iadd (8801273521/10000000000) (9307999817/10000000000) (imul_nn (9046984527/10000000000) (9062288811/10000000000) pt43.2 hd3.1 (by norm_num)) (imul_px (-122855503/5000000000) (122855503/5000000000) pt43.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (923515529/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2377273299/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (8801273521/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9307999817/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (464775541/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (68625989/250000000) := imul_nn (464775541/2500000000) (68625989/250000000) hp3 hc3 (by norm_num)
  have hi3 : (4429396729/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (671747221/1250000000) := imul_nn (4429396729/10000000000) (671747221/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (1330793911/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (830870653/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2205400713/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (10534355423/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4r : (2203514886998583741/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (111111493043830517/6400000000000000) := imul_nn (2203514886998583741/128000000000000000) (111111493043830517/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1218591/262144) (1256929/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (4835/1024) (19169/262144) (by norm_num) hx4
  have hc4r : (-127710083/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (164822699/2000000000) := cos_encl2 _ (4835/1024) (isub (-127710083/2000000000) (164822699/2000000000) (imul_nn (18531469/2000000000) (18581147/2000000000) pt44.1 hd4.1 (by norm_num)) (imul_nx (-9140097/125000000) (9140097/125000000) pt44.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-200127241/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9966040389/10000000000) := sin_encl2 _ (4835/1024) (iadd (-200127241/200000000) (-9966040389/10000000000) (imul_py (-9999568417/10000000000) (-4986417011/5000000000) pt44.2 hd4.1 (by norm_num)) (imul_px (-6793633/10000000000) (6793633/10000000000) pt44.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-127710083/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (164822699/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-200127241/200000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9966040389/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-79818821/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (206028423/5000000000) := imul_px (-79818821/2500000000) (206028423/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2501591109/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-838040479/2000000000) := imul_px (-2501591109/5000000000) (-838040479/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (6334694271/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (545047711/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1909210317/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1586038257/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5r : (5116403123625037893/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (257992897363328897/12800000000000000) := imul_nn (5116403123625037893/256000000000000000) (257992897363328897/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1191433/1048576) (1369591/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2501/2048) (89079/1048576) (by norm_num) hx5
  have hc5r : (2614772369/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5279251/12500000) := cos_encl2 _ (2501/2048) (isub (2614772369/10000000000) (5279251/12500000) (imul_nn (341290663/1000000000) (3425266539/10000000000) pt45.1 hd5.1 (by norm_num)) (imul_px (-798134261/10000000000) (798134261/10000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9070194963/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9686065573/10000000000) := sin_encl2 _ (2501/2048) (iadd (9070194963/10000000000) (9686065573/10000000000) (imul_nn (9361179421/10000000000) (1879016223/2000000000) pt45.2 hd5.1 (by norm_num)) (imul_px (-145492229/5000000000) (145492229/5000000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2614772369/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5279251/12500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9070194963/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (9686065573/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (956263261/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (188876299/1000000000) := imul_nn (956263261/10000000000) (188876299/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (3317112541/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1082935473/2500000000) := imul_nn (3317112541/10000000000) (1082935473/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (1822739383/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (5304763183/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (285421327/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (266897373/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp40 rp41 h1 h2
  have hx6r : (5696003352673017659/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (574438085834799767/25600000000000000) := imul_nn (5696003352673017659/256000000000000000) (574438085834799767/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3565635/1048576) (3764157/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3579/1024) (99261/1048576) (by norm_num) hx6
  have hc6r : (-303415987/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9011820653/10000000000) := cos_encl2 _ (3579/1024) (isub (-303415987/312500000) (-9011820653/10000000000) (imul_py (-9381583259/10000000000) (-4669774489/5000000000) pt46.1 hd6.1 (by norm_num)) (imul_nx (-13109133/400000000) (13109133/400000000) pt46.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-543768863/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-19988029/78125000) := sin_encl2 _ (3579/1024) (iadd (-543768863/1250000000) (-19988029/78125000) (imul_py (-1731032609/5000000000) (-1723276699/5000000000) pt46.2 hd6.1 (by norm_num)) (imul_nx (-444042843/5000000000) (444042843/5000000000) pt46.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-303415987/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9011820653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-543768863/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-19988029/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-1981905579/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2940815671/10000000000) := imul_px (-1981905579/5000000000) (-2940815671/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-887971127/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-834901429/10000000000) := imul_px (-887971127/5000000000) (-834901429/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1663573187/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1533742139/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5359590921/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (9840993491/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-958588837/2500000000) (-124767989/1000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (66555232569/10000000000) (123243066923/10000000000) hT hI6 (by norm_num)
  have e3 := icmul (-5945716737/2500000000) (-8822447013/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (38938010273/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (104350493007/10000000000) := iadd (38938010273/10000000000) (104350493007/10000000000) (iadd (62720877221/10000000000) (121995387033/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (41316399699/10000000000) (19207723819/2000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2460248373/5000000000) (-401969319/2000000000) hM hI6 (by norm_num)
  have f3 := icmul (-2663913381/2500000000) (-2504704287/5000000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (12083913717/2500000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (22322953873/2000000000) := isub (12083913717/2500000000) (22322953873/2000000000) (isub (21663123147/5000000000) (100959115841/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (275701469/2500000000) (1981905579/10000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-11120450911/5000000000) (-5183889927/5000000000) hT hi6 (by norm_num)
  have hY := iadd (-10569047973/5000000000) (-335434971/400000000) u1 u2 (by norm_num)
  have v1 := imul_px (-496405413/100000000) (-36518957101/10000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (62617607/2000000000) (887971127/10000000000) hM hi6 (by norm_num)
  have hYI := isub (-50528512427/10000000000) (-2302002821/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-314297973633/2000000000) (-1543934478759/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1603/512) hT h2s (by norm_num)
  have g1 := imul_nx (454042671013/10000000000) (155727226853/2500000000) hw hr6 (by norm_num)
  have g2 := imul_px (-347514091/625000000) (0) hwi hi6 (by norm_num)
  have hZ := iadd (448482445557/10000000000) (155727226853/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-496405413/400000000) (0) hwi hr6 (by norm_num)
  have g4 := imul_nx (128903310259/10000000000) (279087525861/10000000000) hw hi6 (by norm_num)
  have hZI := isub (-145748830593/5000000000) (-128903310259/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6169983783/1250000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (123571053583/10000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7837887351/1250000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (67544350913/5000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6169983783/1250000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7837887351/1250000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (1/2) (5/8) (1603/128) (856159/2097152) (6169983783/1250000000) (7837887351/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (197/16) ≤ t) (h4 : t ≤ (1603/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (197/16) ≤ t ∧ t ≤ (1603/128) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (68274997285062879/8000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (555557465219508451/64000000000000000) := imul_nn (68274997285062879/8000000000000000) (555557465219508451/64000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1180191/524288) (1256929/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (595/256) (38369/524288) (by norm_num) hx2
  have hc2r : (-1475030207/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3144653393/5000000000) := cos_encl2 _ (595/256) (isub (-1475030207/2000000000) (-3144653393/5000000000) (imul_py (-6841389121/10000000000) (-68230687/100000000) pt47.1 hd2.1 (by norm_num)) (imul_px (-266880957/5000000000) (266880957/5000000000) pt47.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (1354662473/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (7794191109/10000000000) := sin_encl2 _ (595/256) (iadd (1354662473/2000000000) (7794191109/10000000000) (imul_nn (3636993077/5000000000) (182337933/250000000) pt47.2 hd2.1 (by norm_num)) (imul_nx (-500673789/10000000000) (500673789/10000000000) pt47.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1475030207/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-3144653393/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (1354662473/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (7794191109/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-239109741/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-93491083/250000000) := imul_px (-239109741/500000000) (-93491083/250000000) hp2 hc2 (by norm_num)
  have hi2 : (1006858673/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4043127/8000000) := imul_nn (1006858673/2500000000) (4043127/8000000) hp2 hs2 (by norm_num)
  have hS2 : (260890259/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (156508917/250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1006858673/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4043127/8000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (108213310433717033/8000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (1761075498736405397/128000000000000000) := imul_nn (108213310433717033/8000000000000000) (1761075498736405397/128000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (503469/524288) (624979/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (551/512) (60755/524288) (by norm_num) hx3
  have hc3r : (369521619/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1441733593/2500000000) := cos_encl2 _ (551/512) (isub (369521619/1000000000) (1441733593/2500000000) (imul_nn (471513909/1000000000) (296688217/625000000) pt48.1 hd3.1 (by norm_num)) (imul_px (-10199229/100000000) (10199229/100000000) pt48.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (2048071837/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (9351558727/10000000000) := sin_encl2 _ (551/512) (iadd (2048071837/2500000000) (9351558727/10000000000) (imul_nn (1092796953/1250000000) (8801470451/10000000000) pt48.2 hd3.1 (by norm_num)) (imul_px (-137522069/2500000000) (137522069/2500000000) pt48.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (369521619/1000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1441733593/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (2048071837/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (9351558727/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (81052941/500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (725578387/2500000000) := imul_nn (81052941/500000000) (725578387/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (3593884357/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (470634029/1000000000) := imul_nn (3593884357/10000000000) (470634029/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (427429/625000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2290667557/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (7621319049/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (122003113/125000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (136549994570217363/8000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (111111493043830517/6400000000000000) := imul_nn (136549994570217363/8000000000000000) (111111493043830517/6400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (1180191/262144) (1256929/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (595/128) (38369/262144) (by norm_num) hx4
  have hc4r : (-6561713/31250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (828435709/10000000000) := cos_encl2 _ (595/128) (isub (-6561713/31250000) (828435709/10000000000) (imul_py (-31953949/500000000) (-632233471/10000000000) pt49.1 hd4.1 (by norm_num)) (imul_nx (-73033459/500000000) (73033459/500000000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-10073097521/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889561129/5000000000) := sin_encl2 _ (595/128) (iadd (-10073097521/10000000000) (-4889561129/5000000000) (imul_py (-997955801/1000000000) (-9872661769/10000000000) pt49.2 hd4.1 (by norm_num)) (imul_nx (-93539511/10000000000) (93539511/10000000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (-6561713/31250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (828435709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-10073097521/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4889561129/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (-882835677/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (174157219/5000000000) := imul_px (-882835677/10000000000) (174157219/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-2117608681/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-1728720157/5000000000) := imul_px (-2117608681/5000000000) (-1728720157/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (5956028323/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4755492333/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3386101687/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3151404363/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (317059268749333899/16000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (257992897363328897/12800000000000000) := imul_nn (317059268749333899/16000000000000000) (257992897363328897/12800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1013257/1048576) (1369591/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (2327/2048) (178167/1048576) (by norm_num) hx5
  have hc5r : (2608188193/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (5751369971/10000000000) := cos_encl2 _ (2327/2048) (isub (2608188193/10000000000) (5751369971/10000000000) (imul_nn (82987833/200000000) (2105083257/5000000000) pt50.1 hd5.1 (by norm_num)) (imul_px (-1541203457/10000000000) (1541203457/10000000000) pt50.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (4112115179/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (489294617/500000000) := sin_encl2 _ (2327/2048) (iadd (4112115179/5000000000) (489294617/500000000) (imul_nn (893959361/1000000000) (141727017/156250000) pt50.2 hd5.1 (by norm_num)) (imul_px (-178840813/2500000000) (178840813/2500000000) pt50.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (2608188193/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (5751369971/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (4112115179/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (489294617/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (195007439/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (2103367909/10000000000) := imul_nn (195007439/2500000000) (2103367909/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2459617147/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3578857213/10000000000) := imul_nn (2459617147/10000000000) (3578857213/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (6736058079/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (464574103/400000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2922859417/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9881665939/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp52 rp53 h1 h2
  have hx6r : (352976615437742837/16000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (574438085834799767/25600000000000000) := imul_nn (352976615437742837/16000000000000000) (574438085834799767/25600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3367339/1048576) (3763797/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1741/512) (198229/1048576) (by norm_num) hx6
  have hc6r : (-10150786879/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9010438049/10000000000) := cos_encl2 _ (1741/512) (isub (-10150786879/10000000000) (-9010438049/10000000000) (imul_py (-9666982981/10000000000) (-9494241947/10000000000) pt51.1 hd6.1 (by norm_num)) (imul_nx (-241901949/5000000000) (241901949/5000000000) pt51.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2193345469/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-685953249/10000000000) := sin_encl2 _ (1741/512) (iadd (-2193345469/5000000000) (-685953249/10000000000) (imul_py (-2559187381/10000000000) (-1256728403/5000000000) pt51.2 hd6.1 (by norm_num)) (imul_nx (-1827503557/10000000000) (1827503557/10000000000) pt51.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-10150786879/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-9010438049/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2193345469/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-685953249/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3312496059/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-235034817/1000000000) := imul_px (-3312496059/10000000000) (-235034817/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-357876109/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-22366129/1250000000) := imul_px (-357876109/2500000000) (-22366129/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (171178101/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1852800881/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2207107199/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (9702736907/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-868500413/2500000000) (-171178101/2000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (2174000591/400000000) (60755809617/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (-9937488177/5000000000) (-705104451/500000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (31001036769/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (106553639709/10000000000) := iadd (31001036769/10000000000) (106553639709/10000000000) (iadd (50876013123/10000000000) (120655728729/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (42152607371/10000000000) (58008590083/5000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-3638526341/10000000000) (-1103553599/10000000000) hM hI6 (by norm_num)
  have f3 := icmul (-1073628327/1250000000) (-67098387/625000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (22164867581/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (128244733123/10000000000) := isub (22164867581/5000000000) (128244733123/10000000000) (isub (4325616097/1000000000) (119655706507/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (293793521/5000000000) (1242186023/10000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-1120459771/625000000) (-1101531853/5000000000) hT hi6 (by norm_num)
  have hY := iadd (-8669884647/5000000000) (-960877683/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10370959341/2500000000) (-28938661843/10000000000) hT hr6 (by norm_num)
  have v2 := imul_nx (22366129/5000000000) (134203541/2500000000) hM hi6 (by norm_num)
  have hYI := isub (-5252581441/1250000000) (-28983394101/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-314235473633/2000000000) (-38849/256) hm hsq (by norm_num)
  have hwi := imul_nn (197/64) (1603/256) hT h2s (by norm_num)
  have g1 := imul_nx (71334903169/2000000000) (130112971001/2500000000) hw hr6 (by norm_num)
  have g2 := imul_px (-1120459771/1250000000) (-275382963/5000000000) hwi hi6 (by norm_num)
  have hZ := iadd (347710837677/10000000000) (259950559039/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-10370959341/5000000000) (-361733273/500000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (27153179547/10000000000) (56228684307/2500000000) hw hi6 (by norm_num)
  have hZI := isub (-24565665591/1000000000) (-34387845007/10000000000) g3 g4 (by norm_num)
  have hPR2 : (36310792799/10000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (122444373219/10000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (55409534213/10000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (148777449929/10000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (36310792799/10000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (55409534213/10000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (5/8) (3/4) (1603/128) (1368723/4194304) (36310792799/10000000000) (55409534213/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1603/128) ≤ t) (h4 : t ≤ (3233/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1603/128) ≤ t ∧ t ≤ (3233/256) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp28 rp29 h1 h2
  have hx2r : (555557465218049721/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1120472417376588161/128000000000000000) := imul_nn (555557465218049721/64000000000000000) (1120472417376588161/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2513855/1048576) (2590785/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4985/2048) (38465/1048576) (by norm_num) hx2
  have hc2r : (-783824131/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1839072261/2500000000) := cos_encl2 _ (4985/2048) (isub (-783824131/1000000000) (-1839072261/2500000000) (imul_py (-151996437/200000000) (-949338563/1250000000) pt54.1 hd2.1 (by norm_num)) (imul_px (-11920973/500000000) (11920973/500000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6216281167/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1355644787/2000000000) := sin_encl2 _ (4985/2048) (iadd (6216281167/10000000000) (1355644787/2000000000) (imul_nn (324753303/500000000) (3249719521/5000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-278784893/10000000000) (278784893/10000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-783824131/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1839072261/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6216281167/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1355644787/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-554247489/1000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-596245267/1250000000) := imul_px (-554247489/1000000000) (-596245267/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (4030758663/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4792929239/10000000000) := imul_nn (4030758663/10000000000) (4792929239/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (445752511/1000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (653754733/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (4030758663/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4792929239/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp31 rp32 h1 h2
  have hx3r : (880537749366743167/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3551813529266873767/256000000000000000) := imul_nn (880537749366743167/64000000000000000) (3551813529266873767/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (624967/524288) (685753/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5/4) (30393/524288) (by norm_num) hx3
  have hc3r : (2597798547/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1851675227/5000000000) := cos_encl2 _ (5/4) (isub (2597798547/10000000000) (1851675227/5000000000) (imul_nn (3147925377/10000000000) (394152953/1250000000) pt55.1 hd3.1 (by norm_num)) (imul_px (-55012683/1000000000) (55012683/1000000000) pt55.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9291108231/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2418159679/2500000000) := sin_encl2 _ (5/4) (iadd (9291108231/10000000000) (2418159679/2500000000) (imul_nn (9473900753/10000000000) (4744923097/5000000000) pt55.2 hd3.1 (by norm_num)) (imul_px (-91396261/5000000000) (91396261/5000000000) pt55.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2597798547/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1851675227/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9291108231/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2418159679/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (1307388113/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (1069065503/5000000000) := imul_nn (1307388113/10000000000) (1069065503/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (29224467/62500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1396125549/2500000000) := imul_nn (29224467/62500000) (1396125549/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (5764913223/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (736816887/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8706673383/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2075486287/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp34 rp35 h1 h2
  have hx4r : (1111114930436844837/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (224094483475174087/12800000000000000) := imul_nn (1111114930436844837/64000000000000000) (224094483475174087/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5027227/1048576) (5181029/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9969/2048) (76901/1048576) (by norm_num) hx4
  have hc4r : (817914817/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (70974843/312500000) := cos_encl2 _ (9969/2048) (isub (817914817/10000000000) (70974843/312500000) (imul_nn (771237619/5000000000) (309326911/2000000000) pt56.1 hd4.1 (by norm_num)) (imul_nx (-724560421/10000000000) (724560421/10000000000) pt56.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-999310001/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869837587/5000000000) := sin_encl2 _ (9969/2048) (iadd (-999310001/1000000000) (-4869837587/5000000000) (imul_py (-4939836069/5000000000) (-4926551523/5000000000) pt56.2 hd4.1 (by norm_num)) (imul_px (-3544621/312500000) (3544621/312500000) pt56.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (817914817/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (70974843/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-999310001/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4869837587/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (343890701/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1135597759/10000000000) := imul_nn (343890701/10000000000) (1135597759/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4996551197/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2047513789/5000000000) := imul_px (-4996551197/10000000000) (-2047513789/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1527200981/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8503766629/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1855061093/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (6282403857/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp37 rp38 h1 h2
  have hx5r : (2579928973630366701/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (520331277090232267/25600000000000000) := imul_nn (2579928973630366701/128000000000000000) (520331277090232267/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (85599/65536) (96737/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (2849/2048) (5569/65536) (by norm_num) hx5
  have hc5r : (944643619/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2623258433/10000000000) := cos_encl2 _ (2849/2048) (isub (944643619/10000000000) (2623258433/10000000000) (imul_nn (222590593/1250000000) (446794327/2500000000) pt57.1 hd5.1 (by norm_num)) (imul_px (-6688649/80000000) (6688649/80000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (603225803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4995435703/5000000000) := sin_encl2 _ (2849/2048) (iadd (603225803/625000000) (4995435703/5000000000) (imul_nn (4901740189/5000000000) (2459750969/2500000000) pt57.2 hd5.1 (by norm_num)) (imul_px (-15186753/1000000000) (15186753/1000000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (944643619/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2623258433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (603225803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4995435703/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (69094197/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (1173157291/10000000000) := imul_nn (69094197/2000000000) (1173157291/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (3529746179/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4468055257/10000000000) := imul_nn (3529746179/10000000000) (4468055257/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (6454274909/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (120961549/125000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1447973673/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (5375229557/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp40 rp41 h1 h2
  have hx6r : (2872190429171074963/128000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1158551672803435837/51200000000000000) := imul_nn (2872190429171074963/128000000000000000) (1158551672803435837/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3763789/1048576) (3962291/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (7545/2048) (99251/1048576) (by norm_num) hx6
  have hc6r : (-9052926759/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-200930791/250000000) := cos_encl2 _ (7545/2048) (isub (-9052926759/10000000000) (-200930791/250000000) (imul_py (-1712852293/2000000000) (-4262948467/5000000000) pt58.1 hd6.1 (by norm_num)) (imul_nx (-244332647/5000000000) (244332647/5000000000) pt58.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1493332431/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4328934571/10000000000) := sin_encl2 _ (7545/2048) (iadd (-1493332431/2500000000) (-4328934571/10000000000) (imul_py (-5162695573/10000000000) (-2569784361/5000000000) pt58.2 hd6.1 (by norm_num)) (imul_nx (-810634151/10000000000) (810634151/10000000000) pt58.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-9052926759/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-200930791/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1493332431/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4328934571/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3695843087/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2622779311/10000000000) := imul_px (-3695843087/10000000000) (-2622779311/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-48772049/200000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-88290973/625000000) := imul_px (-48772049/200000000) (-88290973/625000000) hp6 hs6 (by norm_num)
  have hS6 : (1379215911/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (7054144609/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (960253183/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (4668901773/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2486013/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp60 rp61 h1 h2
  have hx7r : (3119293968934169537/128000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1572781877974676883/64000000000000000) := imul_nn (3119293968934169537/128000000000000000) (1572781877974676883/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 3 (2894031/524288) (3001649/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (11515/2048) (53809/524288) (by norm_num) hx7
  have hc7r : (1806181641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (426292179/500000000) := cos_encl2 _ (11515/2048) (isub (1806181641/2500000000) (426292179/500000000) (imul_nn (1570898373/2000000000) (7896078279/10000000000) pt59.1 hd7.1 (by norm_num)) (imul_nx (-629765301/10000000000) (629765301/10000000000) pt59.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (-217078523/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1323351667/2500000000) := sin_encl2 _ (11515/2048) (iadd (-217078523/312500000) (-1323351667/2500000000) (imul_py (-6136118303/10000000000) (-6103801101/10000000000) pt59.2 hd7.1 (by norm_num)) (imul_px (-810394433/10000000000) (810394433/10000000000) pt59.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1806181641/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (426292179/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (-217078523/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1323351667/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (428217987/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1611233597/5000000000) := imul_nn (428217987/2000000000) (1611233597/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (-1312768009/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (-784365999/5000000000) := imul_px (-1312768009/5000000000) (-784365999/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (4899521757/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (10276611803/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2175729897/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1942267887/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have e1 := imul_py (-2569152951/5000000000) (-918660329/5000000000) hM hS7 (by norm_num)
  have e2 := imul_nn (27247617381/10000000000) (9811487623/1000000000) hT hI7 (by norm_num)
  have e3 := icmul (2997525909/2000000000) (11278635179/5000000000) (((7:ℕ)):ℝ) (by positivity) hr7 (by norm_num)
  have hPR : (1159279407/312500000) ≤ PRe 7 σ t ∧ PRe 7 σ t ≤ (11883482593/1000000000) := iadd (1159279407/312500000) (11883482593/1000000000) (iadd (22109311479/10000000000) (24069388893/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (61358854503/10000000000) (32445591757/2500000000) hT hS7 (by norm_num)
  have f2 := imul_py (-1942267887/5000000000) (-815898711/10000000000) hM hI7 (by norm_num)
  have f3 := icmul (-9189376063/5000000000) (-5490561993/5000000000) (((7:ℕ)):ℝ) (by positivity) hi7 (by norm_num)
  have hPI : (182889693/25000000) ≤ PIm 7 σ t ∧ PIm 7 σ t ≤ (9502853433/625000000) := isub (182889693/25000000) (9502853433/625000000) (isub (31087376607/5000000000) (66833451401/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1611233597/10000000000) (-32116349/400000000) hM hr7 (by norm_num)
  have u2 := imul_px (-8289412057/2500000000) (-19645917131/10000000000) hT hi7 (by norm_num)
  have hY := iadd (-1390755273/400000000) (-39939113/19531250) u1 u2 (by norm_num)
  have v1 := imul_nn (13406902991/5000000000) (40696236087/10000000000) hT hr7 (by norm_num)
  have v2 := imul_nx (588274499/10000000000) (1312768009/10000000000) hM hi7 (by norm_num)
  have hYI := isub (25501037973/10000000000) (10026990397/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-5/16) (-3/16) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1598017730713/10000000000) (-392559967041/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (3233/1024) hT h2s (by norm_num)
  have g1 := imul_py (-257477985633/5000000000) (-168101238863/5000000000) hw hr7 (by norm_num)
  have g2 := imul_px (-8289412057/10000000000) (0) hwi hi7 (by norm_num)
  have hZ := iadd (-523245383323/10000000000) (-168101238863/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (5087029511/5000000000) hwi hr7 (by norm_num)
  have g4 := imul_nx (61582138143/2500000000) (419565310939/10000000000) hw hi7 (by norm_num)
  have hZI := isub (-419565310939/10000000000) (-4723089871/200000000) g3 g4 (by norm_num)
  have hPR2 : (8218448449/2000000000) ≤ PRe2 7 σ t ∧ PRe2 7 σ t ≤ (66108428197/5000000000) := PRe2_encl 7 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1924282851/400000000) ≤ PIm2 7 σ t ∧ PIm2 7 σ t ≤ (34120943231/2500000000) := PIm2_encl 7 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8218448449/2000000000)^2 ≤ PRe2 7 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1924282851/400000000)^2 ≤ PIm2 7 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 7 σ t (1/2) (5/8) (3233/256) (3170597/8388608) (8218448449/2000000000) (1924282851/400000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp7.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (3233/256) ≤ t) (h4 : t ≤ (815/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3233/256) ≤ t ∧ t ≤ (815/64) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp63 rp64 h1 h2
  have hx2r : (1120472417373646131/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (56491495215707971/6400000000000000) := imul_nn (1120472417373646131/128000000000000000) (56491495215707971/6400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2590045/1048576) (2667171/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2567/1024) (38563/1048576) (by norm_num) hx2
  have hc2r : (-8270237977/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957159089/2500000000) := cos_encl2 _ (2567/1024) (isub (-8270237977/10000000000) (-1957159089/2500000000) (imul_py (-1006519979/1250000000) (-8046714501/10000000000) pt62.1 hd2.1 (by norm_num)) (imul_px (-43615629/2000000000) (43615629/2000000000) pt62.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (5629675677/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (6225946959/10000000000) := sin_encl2 _ (2567/1024) (iadd (5629675677/10000000000) (6225946959/10000000000) (imul_nn (5925806277/10000000000) (5929816359/10000000000) pt62.2 hd2.1 (by norm_num)) (imul_nx (-1480653/50000000) (1480653/50000000) pt62.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8270237977/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957159089/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (5629675677/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6225946959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1169588547/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-331311609/625000000) := imul_px (-1169588547/2000000000) (-331311609/625000000) hp2 hc2 (by norm_num)
  have hi2 : (1906004389/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (275150647/625000000) := imul_nn (1906004389/5000000000) (275150647/625000000) hp2 hs2 (by norm_num)
  have hS2 : (830411453/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (293688391/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (1906004389/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (275150647/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp66 rp67 h1 h2
  have hx3r : (1775906764630493237/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (179073803053046837/12800000000000000) := imul_nn (1775906764630493237/128000000000000000) (179073803053046837/12800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1371193/1048576) (1492935/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2797/2048) (60871/1048576) (by norm_num) hx3
  have hc3r : (292922913/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2604739929/10000000000) := cos_encl2 _ (2797/2048) (isub (292922913/2000000000) (2604739929/10000000000) (imul_nn (101648081/500000000) (1018196437/5000000000) pt65.1 hd3.1 (by norm_num)) (imul_px (-113669411/2000000000) (113669411/2000000000) pt65.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4827874197/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2477168679/2500000000) := sin_encl2 _ (2797/2048) (iadd (4827874197/5000000000) (2477168679/2500000000) (imul_nn (488698163/500000000) (195809197/200000000) pt65.2 hd3.1 (by norm_num)) (imul_px (-59107433/5000000000) (59107433/5000000000) pt65.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (292922913/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2604739929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4827874197/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2477168679/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (2467133/31250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (751923869/5000000000) := imul_nn (2467133/31250000) (751923869/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (162650407/312500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1430194421/2500000000) := imul_nn (162650407/312500000) (1430194421/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (197661593/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (3101430997/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (4508410901/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2530797009/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp69 rp70 h1 h2
  have hx4r : (2240944834748795607/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (11298299043134357/640000000000000) := imul_nn (2240944834748795607/128000000000000000) (11298299043134357/640000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5181023/1048576) (5334433/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10269/2048) (76705/1048576) (by norm_num) hx4
  have hc4r : (453141229/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (734115589/2000000000) := cos_encl2 _ (10269/2048) (isub (453141229/2000000000) (734115589/2000000000) (imul_nn (1482082989/5000000000) (92878691/312500000) pt68.1 hd4.1 (by norm_num)) (imul_nx (-698459833/10000000000) (698459833/10000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1220691361/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9305153841/10000000000) := sin_encl2 _ (10269/2048) (iadd (-1220691361/1250000000) (-9305153841/10000000000) (imul_py (-9548115727/10000000000) (-4761284501/5000000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-217415161/10000000000) (217415161/10000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (453141229/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (734115589/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1220691361/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9305153841/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (259707629/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1835289411/10000000000) := imul_nn (259707629/2500000000) (1835289411/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4882766609/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-2133215243/5000000000) := imul_px (-4882766609/10000000000) (-2133215243/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (5980370341/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1607630281/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (4134055193/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (117135151/200000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp72 rp73 h1 h2
  have hx5r : (5203312770896428911/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (26233837972690337/1280000000000000) := imul_nn (5203312770896428911/256000000000000000) (26233837972690337/1280000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1547131/1048576) (1725573/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (799/512) (89221/1048576) (by norm_num) hx5
  have hc5r : (-93588921/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (476662897/5000000000) := cos_encl2 _ (799/512) (isub (-93588921/1250000000) (476662897/5000000000) (imul_nn (51060851/5000000000) (25623181/2500000000) pt71.1 hd5.1 (by norm_num)) (imul_px (-85083307/1000000000) (85083307/1000000000) pt71.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9954556123/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10008195627/10000000000) := sin_encl2 _ (799/512) (iadd (9954556123/10000000000) (10008195627/10000000000) (imul_nn (9963277001/10000000000) (9999474749/10000000000) pt71.2 hd5.1 (by norm_num)) (imul_px (-4360439/5000000000) (4360439/5000000000) pt71.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-93588921/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (476662897/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9954556123/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10008195627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-334834033/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (213170211/5000000000) := imul_px (-334834033/10000000000) (213170211/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (125805929/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (4475802887/10000000000) := imul_nn (125805929/312500000) (4475802887/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1411384077/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8464491827/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (8159844921/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (10332560437/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp75 rp76 h1 h2
  have hx6r : (5792758364011282193/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (58411358696863607/2560000000000000) := imul_nn (5792758364011282193/256000000000000000) (58411358696863607/2560000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (495243/131072) (520053/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (1983/512) (12405/131072) (by norm_num) hx6
  have hc6r : (-63079737/78125000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1355308083/2000000000) := cos_encl2 _ (1983/512) (isub (-63079737/78125000) (-1355308083/2000000000) (imul_py (-7442038387/10000000000) (-1852177091/2500000000) pt74.1 hd6.1 (by norm_num)) (imul_nx (-632167949/10000000000) (632167949/10000000000) pt74.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1476771987/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1486319151/2500000000) := sin_encl2 _ (1983/512) (iadd (-1476771987/2000000000) (-1486319151/2500000000) (imul_py (-6679525781/10000000000) (-3324805379/5000000000) pt74.2 hd6.1 (by norm_num)) (imul_nx (-352167077/5000000000) (352167077/5000000000) pt74.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-63079737/78125000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1355308083/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1476771987/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1486319151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-3296282017/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2473419543/10000000000) := imul_px (-3296282017/10000000000) (-2473419543/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1507224593/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-86800417/400000000) := imul_px (-1507224593/5000000000) (-86800417/400000000) hp6 hs6 (by norm_num)
  have hS6 : (2349254291/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1497768071/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1029079147/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2040637503/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-1497768071/5000000000) (-32118711/312500000) hM hS6 (by norm_num)
  have e2 := imul_nn (16245180089/2500000000) (10394497281/1000000000) hT hI6 (by norm_num)
  have e3 := icmul (-9888846051/5000000000) (-7420258629/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (2637968257/625000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (110095821/12500000) := iadd (2637968257/625000000) (110095821/12500000) (iadd (30992592107/5000000000) (51458587029/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (14834256099/5000000000) (76292561117/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-2040637503/5000000000) (-1125555317/5000000000) hM hI6 (by norm_num)
  have f3 := icmul (-4521673779/2500000000) (-260401251/200000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (22469842691/5000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (98460531239/10000000000) := isub (22469842691/5000000000) (98460531239/10000000000) (isub (1994976427/625000000) (80373836123/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (21642421/200000000) (1648141009/10000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-38387126353/10000000000) (-13702429109/5000000000) hT hi6 (by norm_num)
  have hY := iadd (-37305005303/10000000000) (-25756717209/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-41976091311/10000000000) (-1249463341/400000000) hT hr6 (by norm_num)
  have v2 := imul_nx (23734489/250000000) (1507224593/10000000000) hM hi6 (by norm_num)
  have hYI := isub (-679426811/156250000) (-6437192617/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-7/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1624455566407/10000000000) (-199635028839/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (815/512) hT h2s (by norm_num)
  have g1 := imul_nx (197512472719/5000000000) (535466367097/10000000000) hw hr6 (by norm_num)
  have g2 := imul_px (-959678159/2000000000) (0) hwi hi6 (by norm_num)
  have hZ := iadd (390226554643/10000000000) (535466367097/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2623505707/5000000000) (0) hwi hr6 (by norm_num)
  have g4 := imul_nx (17328403751/500000000) (97936775197/2000000000) hw hi6 (by norm_num)
  have hZI := isub (-494930887399/10000000000) (-17328403751/500000000) g3 g4 (by norm_num)
  have hPR2 : (30252831987/5000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (114166192329/10000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (54158626821/10000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (23077748741/2000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (30252831987/5000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (54158626821/10000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (1/2) (9/16) (815/64) (856159/2097152) (30252831987/5000000000) (54158626821/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (3233/256) ≤ t) (h4 : t ≤ (815/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3233/256) ≤ t ∧ t ≤ (815/64) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_mid 2 (by norm_num) rp77 rp78 h1 h2
  have hx2r : (1120472417373646131/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (56491495215707971/6400000000000000) := imul_nn (1120472417373646131/128000000000000000) (56491495215707971/6400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2590045/1048576) (2667171/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2567/1024) (38563/1048576) (by norm_num) hx2
  have hc2r : (-8270237977/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957159089/2500000000) := cos_encl2 _ (2567/1024) (isub (-8270237977/10000000000) (-1957159089/2500000000) (imul_py (-1006519979/1250000000) (-8046714501/10000000000) pt62.1 hd2.1 (by norm_num)) (imul_px (-43615629/2000000000) (43615629/2000000000) pt62.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (5629675677/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (6225946959/10000000000) := sin_encl2 _ (2567/1024) (iadd (5629675677/10000000000) (6225946959/10000000000) (imul_nn (5925806277/10000000000) (5929816359/10000000000) pt62.2 hd2.1 (by norm_num)) (imul_nx (-1480653/50000000) (1480653/50000000) pt62.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8270237977/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957159089/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (5629675677/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6225946959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-700001107/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-25381207/50000000) := imul_px (-700001107/1250000000) (-25381207/50000000) hp2 hc2 (by norm_num)
  have hi2 : (730078431/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (526970297/1250000000) := imul_nn (730078431/2000000000) (526970297/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (549998893/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (24618793/50000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (730078431/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (526970297/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_mid 3 (by norm_num) rp79 rp80 h1 h2
  have hx3r : (1775906764630493237/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (179073803053046837/12800000000000000) := imul_nn (1775906764630493237/128000000000000000) (179073803053046837/12800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1371193/1048576) (1492935/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2797/2048) (60871/1048576) (by norm_num) hx3
  have hc3r : (292922913/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2604739929/10000000000) := cos_encl2 _ (2797/2048) (isub (292922913/2000000000) (2604739929/10000000000) (imul_nn (101648081/500000000) (1018196437/5000000000) pt65.1 hd3.1 (by norm_num)) (imul_px (-113669411/2000000000) (113669411/2000000000) pt65.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4827874197/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2477168679/2500000000) := sin_encl2 _ (2797/2048) (iadd (4827874197/5000000000) (2477168679/2500000000) (imul_nn (488698163/500000000) (195809197/200000000) pt65.2 hd3.1 (by norm_num)) (imul_px (-59107433/5000000000) (59107433/5000000000) pt65.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (292922913/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2604739929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4827874197/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2477168679/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (737093211/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (351013491/2500000000) := imul_nn (737093211/10000000000) (351013491/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2429713169/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (5341152817/10000000000) := imul_nn (2429713169/5000000000) (5341152817/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (1027416871/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1581953141/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (8509818493/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9556915193/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1763487/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3846195/8388608) := rpow_mid 4 (by norm_num) rp81 rp82 h1 h2
  have hx4r : (2240944834748795607/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (11298299043134357/640000000000000) := imul_nn (2240944834748795607/128000000000000000) (11298299043134357/640000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5181023/1048576) (5334433/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10269/2048) (76705/1048576) (by norm_num) hx4
  have hc4r : (453141229/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (734115589/2000000000) := cos_encl2 _ (10269/2048) (isub (453141229/2000000000) (734115589/2000000000) (imul_nn (1482082989/5000000000) (92878691/312500000) pt68.1 hd4.1 (by norm_num)) (imul_nx (-698459833/10000000000) (698459833/10000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1220691361/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9305153841/10000000000) := sin_encl2 _ (10269/2048) (iadd (-1220691361/1250000000) (-9305153841/10000000000) (imul_py (-9548115727/10000000000) (-4761284501/5000000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-217415161/10000000000) (217415161/10000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (453141229/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (734115589/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1220691361/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9305153841/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (238152941/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (841483983/5000000000) := imul_nn (238152941/2500000000) (841483983/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4477517137/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-156493357/400000000) := imul_px (-4477517137/10000000000) (-156493357/400000000) hp4 hs4 (by norm_num)
  have hS4 : (6089696119/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (801078053/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1008075339/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1411145317/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6135691/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6784993/16777216) := rpow_mid 5 (by norm_num) rp83 rp84 h1 h2
  have hx5r : (5203312770896428911/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (26233837972690337/1280000000000000) := imul_nn (5203312770896428911/256000000000000000) (26233837972690337/1280000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1547131/1048576) (1725573/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (799/512) (89221/1048576) (by norm_num) hx5
  have hc5r : (-93588921/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (476662897/5000000000) := cos_encl2 _ (799/512) (isub (-93588921/1250000000) (476662897/5000000000) (imul_nn (51060851/5000000000) (25623181/2500000000) pt71.1 hd5.1 (by norm_num)) (imul_px (-85083307/1000000000) (85083307/1000000000) pt71.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9954556123/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10008195627/10000000000) := sin_encl2 _ (799/512) (iadd (9954556123/10000000000) (10008195627/10000000000) (imul_nn (9963277001/10000000000) (9999474749/10000000000) pt71.2 hd5.1 (by norm_num)) (imul_px (-4360439/5000000000) (4360439/5000000000) pt71.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-93588921/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (476662897/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9954556123/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10008195627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-302791679/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (385541251/10000000000) := imul_px (-302791679/10000000000) (385541251/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (1820268643/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1011871357/2500000000) := imul_nn (1820268643/5000000000) (1011871357/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (144672611/250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (8396321781/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (3836419321/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1211508337/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5474887/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6123645/16777216) := rpow_mid 6 (by norm_num) rp85 rp86 h1 h2
  have hx6r : (5792758364011282193/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (58411358696863607/2560000000000000) := imul_nn (5792758364011282193/256000000000000000) (58411358696863607/2560000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (495243/131072) (520053/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (1983/512) (12405/131072) (by norm_num) hx6
  have hc6r : (-63079737/78125000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1355308083/2000000000) := cos_encl2 _ (1983/512) (isub (-63079737/78125000) (-1355308083/2000000000) (imul_py (-7442038387/10000000000) (-1852177091/2500000000) pt74.1 hd6.1 (by norm_num)) (imul_nx (-632167949/10000000000) (632167949/10000000000) pt74.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1476771987/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1486319151/2500000000) := sin_encl2 _ (1983/512) (iadd (-1476771987/2000000000) (-1486319151/2500000000) (imul_py (-6679525781/10000000000) (-3324805379/5000000000) pt74.2 hd6.1 (by norm_num)) (imul_nx (-352167077/5000000000) (352167077/5000000000) pt74.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (-63079737/78125000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1355308083/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1476771987/2000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1486319151/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (-2947066621/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (-2211379589/10000000000) := imul_px (-2947066621/10000000000) (-2211379589/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2695091783/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-970057177/5000000000) := imul_px (-2695091783/10000000000) (-970057177/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2839837819/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (386558887/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4977746859/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (3875976171/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have e1 := imul_py (-2705912209/10000000000) (-532469591/5000000000) hM hS6 (by norm_num)
  have e2 := imul_nn (31431749209/5000000000) (49358134053/5000000000) hT hI6 (by norm_num)
  have e3 := icmul (-8841199863/5000000000) (-6634138767/5000000000) (((6:ℕ)):ℝ) (by positivity) hr6 (by norm_num)
  have hPR : (42475186483/10000000000) ≤ PRe 6 σ t ∧ PRe 6 σ t ≤ (8438305139/1000000000) := iadd (42475186483/10000000000) (8438305139/1000000000) (iadd (60157586209/10000000000) (24412832231/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (35864045581/10000000000) (78761373227/10000000000) hT hS6 (by norm_num)
  have f2 := imul_py (-67829583/200000000) (-58332971/312500000) hM hI6 (by norm_num)
  have f3 := icmul (-8085275349/5000000000) (-2910171531/2500000000) (((6:ℕ)):ℝ) (by positivity) hi6 (by norm_num)
  have hPI : (49371386777/10000000000) ≤ PIm 6 σ t ∧ PIm 6 σ t ≤ (3932936123/400000000) := isub (49371386777/10000000000) (3932936123/400000000) (isub (37730700653/10000000000) (82152852377/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (9/16) ≤ σ ∧ σ ≤ (5/8) := ⟨h1, h2⟩
  have h2s : (1/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/4) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (165853469/2000000000) (1289341647/10000000000) hM hr6 (by norm_num)
  have u2 := imul_px (-1372812377/400000000) (-2450152229/1000000000) hT hi6 (by norm_num)
  have hY := iadd (-209319013/62500000) (-23212180643/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-18764525751/5000000000) (-3490913189/1250000000) hT hr6 (by norm_num)
  have v2 := imul_nx (363771441/5000000000) (18423479/156250000) hM hi6 (by norm_num)
  have hYI := isub (-19354077079/5000000000) (-14327424197/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-35/128) (-27/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1624377441407/10000000000) (-99812631607/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (3946533203/2500000000) (815/256) hT h2s (by norm_num)
  have g1 := imul_nx (11036180813/312500000) (119678713437/2500000000) hw hr6 (by norm_num)
  have g2 := imul_px (-8580077357/10000000000) (-1531345143/5000000000) hwi hi6 (by norm_num)
  have hZ := iadd (344577708659/10000000000) (237826081731/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2345565719/2500000000) (-872728297/2500000000) hwi hr6 (by norm_num)
  have g4 := imul_nx (154918335433/5000000000) (437784629483/10000000000) hw hi6 (by norm_num)
  have hZI := isub (-447166892359/10000000000) (-156663792027/5000000000) g3 g4 (by norm_num)
  have hPR2 : (58867078313/10000000000) ≤ PRe2 6 σ t ∧ PRe2 6 σ t ≤ (107734852479/10000000000) := PRe2_encl 6 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (57488159691/10000000000) ≤ PIm2 6 σ t ∧ PIm2 6 σ t ≤ (56662854077/5000000000) := PIm2_encl 6 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (58867078313/10000000000)^2 ≤ PRe2 6 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (57488159691/10000000000)^2 ≤ PIm2 6 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 6 σ t (9/16) (5/8) (815/64) (6123645/16777216) (58867078313/10000000000) (57488159691/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp6.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1603/128) ≤ t) (h4 : t ≤ (3233/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1603/128) ≤ t ∧ t ≤ (3233/256) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (555557465218049721/64000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1120472417376588161/128000000000000000) := imul_nn (555557465218049721/64000000000000000) (1120472417376588161/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2513855/1048576) (2590785/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (4985/2048) (38465/1048576) (by norm_num) hx2
  have hc2r : (-783824131/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1839072261/2500000000) := cos_encl2 _ (4985/2048) (isub (-783824131/1000000000) (-1839072261/2500000000) (imul_py (-151996437/200000000) (-949338563/1250000000) pt54.1 hd2.1 (by norm_num)) (imul_px (-11920973/500000000) (11920973/500000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (6216281167/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (1355644787/2000000000) := sin_encl2 _ (4985/2048) (iadd (6216281167/10000000000) (1355644787/2000000000) (imul_nn (324753303/500000000) (3249719521/5000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-278784893/10000000000) (278784893/10000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-783824131/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1839072261/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (6216281167/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (1355644787/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-5082471777/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2187037309/5000000000) := imul_px (-5082471777/10000000000) (-2187037309/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (3696222037/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4395135399/10000000000) := imul_nn (3696222037/10000000000) (4395135399/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (4917528223/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2812962691/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3696222037/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4395135399/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (880537749366743167/64000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3551813529266873767/256000000000000000) := imul_nn (880537749366743167/64000000000000000) (3551813529266873767/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (624967/524288) (685753/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5/4) (30393/524288) (by norm_num) hx3
  have hc3r : (2597798547/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1851675227/5000000000) := cos_encl2 _ (5/4) (isub (2597798547/10000000000) (1851675227/5000000000) (imul_nn (3147925377/10000000000) (394152953/1250000000) pt55.1 hd3.1 (by norm_num)) (imul_px (-55012683/1000000000) (55012683/1000000000) pt55.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (9291108231/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2418159679/2500000000) := sin_encl2 _ (5/4) (iadd (9291108231/10000000000) (2418159679/2500000000) (imul_nn (9473900753/10000000000) (4744923097/5000000000) pt55.2 hd3.1 (by norm_num)) (imul_px (-91396261/5000000000) (91396261/5000000000) pt55.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (2597798547/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (1851675227/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (9291108231/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2418159679/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (569815679/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (186377779/1000000000) := imul_nn (569815679/5000000000) (186377779/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (254745463/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (194717183/400000000) := imul_nn (254745463/625000000) (194717183/400000000) hp3 hs3 (by norm_num)
  have hS3 : (6057159581/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1872425793/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1554429889/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (4631532487/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1111114930436844837/64000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (224094483475174087/12800000000000000) := imul_nn (1111114930436844837/64000000000000000) (224094483475174087/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5027227/1048576) (5181029/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (9969/2048) (76901/1048576) (by norm_num) hx4
  have hc4r : (817914817/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (70974843/312500000) := cos_encl2 _ (9969/2048) (isub (817914817/10000000000) (70974843/312500000) (imul_nn (771237619/5000000000) (309326911/2000000000) pt56.1 hd4.1 (by norm_num)) (imul_nx (-724560421/10000000000) (724560421/10000000000) pt56.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-999310001/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869837587/5000000000) := sin_encl2 _ (9969/2048) (iadd (-999310001/1000000000) (-4869837587/5000000000) (imul_py (-4939836069/5000000000) (-4926551523/5000000000) pt56.2 hd4.1 (by norm_num)) (imul_px (-3544621/312500000) (3544621/312500000) pt56.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (817914817/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (70974843/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-999310001/1000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-4869837587/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (289176429/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (95492021/1000000000) := imul_nn (289176429/10000000000) (95492021/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (-4201582539/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-344349367/1000000000) := imul_px (-4201582539/10000000000) (-344349367/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (634633601/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4222311691/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1785283453/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (727446413/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (2579928973630366701/128000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (520331277090232267/25600000000000000) := imul_nn (2579928973630366701/128000000000000000) (520331277090232267/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (85599/65536) (96737/65536) hx5r (by norm_num)
  have hd5 := dtrig _ (2849/2048) (5569/65536) (by norm_num) hx5
  have hc5r : (944643619/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2623258433/10000000000) := cos_encl2 _ (2849/2048) (isub (944643619/10000000000) (2623258433/10000000000) (imul_nn (222590593/1250000000) (446794327/2500000000) pt57.1 hd5.1 (by norm_num)) (imul_px (-6688649/80000000) (6688649/80000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (603225803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4995435703/5000000000) := sin_encl2 _ (2849/2048) (iadd (603225803/625000000) (4995435703/5000000000) (imul_nn (4901740189/5000000000) (2459750969/2500000000) pt57.2 hd5.1 (by norm_num)) (imul_px (-15186753/1000000000) (15186753/1000000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (944643619/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (2623258433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (603225803/625000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (4995435703/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (282514173/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (959367531/10000000000) := imul_nn (282514173/10000000000) (959367531/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (2886503833/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (3653821333/10000000000) := imul_nn (2886503833/10000000000) (3653821333/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (6628850183/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (9403990913/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6457070739/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9473392637/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-3526496593/10000000000) (-331442509/2000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (10108090229/1250000000) (119638587483/10000000000) hT hI5 (by norm_num)
  have e3 := icmul (282514173/2000000000) (959367531/2000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (9843849513/1250000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (122778212593/10000000000) := iadd (9843849513/1250000000) (122778212593/10000000000) (iadd (77338225239/10000000000) (58990687469/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (83015990963/10000000000) (118762119617/10000000000) hT hS5 (by norm_num)
  have f2 := imul_py (-3552522239/10000000000) (-403566921/2500000000) hM hI5 (by norm_num)
  have f3 := icmul (2886503833/2000000000) (3653821333/2000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (33180575991/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (107882122691/10000000000) := isub (33180575991/5000000000) (107882122691/10000000000) (isub (84630258647/10000000000) (1911166279/156250000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-14390513/400000000) (-70628543/10000000000) hM hr5 (by norm_num)
  have u2 := imul_nn (18074475173/5000000000) (46143767069/10000000000) hT hi5 (by norm_num)
  have hY := iadd (35789187521/10000000000) (23036569263/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (884512147/2500000000) (12115762609/10000000000) hT hr5 (by norm_num)
  have v2 := imul_py (-1370183/10000000) (-360812979/5000000000) hM hi5 (by norm_num)
  have hYI := isub (2129837273/5000000000) (13485945609/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1597705230713/10000000000) (-392481842041/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1603/512) (3233/512) hT h2s (by norm_num)
  have g1 := imul_py (-76639326123/5000000000) (-5544084151/1250000000) hw hr5 (by norm_num)
  have g2 := imul_nn (4518618793/5000000000) (4614376707/2000000000) hwi hi5 (by norm_num)
  have hZ := iadd (-7212070733/500000000) (-21280789673/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (884512147/10000000000) (1211576261/2000000000) hwi hr5 (by norm_num)
  have g4 := imul_py (-583772945583/10000000000) (-453160136573/10000000000) hw hi5 (by norm_num)
  have hZI := isub (5675558109/125000000) (73728853361/1250000000) g3 g4 (by norm_num)
  have hPR2 : (53310203263/10000000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (52264469503/5000000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (67185589989/10000000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (144478499/12500000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (53310203263/10000000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (67185589989/10000000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (5/8) (3/4) (3233/256) (383481/1048576) (53310203263/10000000000) (67185589989/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3233/256) ≤ t) (h4 : t ≤ (815/64)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3233/256) ≤ t ∧ t ≤ (815/64) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1120472417373646131/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (56491495215707971/6400000000000000) := imul_nn (1120472417373646131/128000000000000000) (56491495215707971/6400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (2590045/1048576) (2667171/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (2567/1024) (38563/1048576) (by norm_num) hx2
  have hc2r : (-8270237977/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1957159089/2500000000) := cos_encl2 _ (2567/1024) (isub (-8270237977/10000000000) (-1957159089/2500000000) (imul_py (-1006519979/1250000000) (-8046714501/10000000000) pt62.1 hd2.1 (by norm_num)) (imul_px (-43615629/2000000000) (43615629/2000000000) pt62.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (5629675677/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (6225946959/10000000000) := sin_encl2 _ (2567/1024) (iadd (5629675677/10000000000) (6225946959/10000000000) (imul_nn (5925806277/10000000000) (5929816359/10000000000) pt62.2 hd2.1 (by norm_num)) (imul_nx (-1480653/50000000) (1480653/50000000) pt62.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-8270237977/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1957159089/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (5629675677/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (6225946959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-268129351/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-930986789/2000000000) := imul_px (-268129351/500000000) (-930986789/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (3347424407/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4037028009/10000000000) := imul_nn (3347424407/10000000000) (4037028009/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (231870649/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1069013211/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (3347424407/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4037028009/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1775906764630493237/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (179073803053046837/12800000000000000) := imul_nn (1775906764630493237/128000000000000000) (179073803053046837/12800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1371193/1048576) (1492935/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2797/2048) (60871/1048576) (by norm_num) hx3
  have hc3r : (292922913/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2604739929/10000000000) := cos_encl2 _ (2797/2048) (isub (292922913/2000000000) (2604739929/10000000000) (imul_nn (101648081/500000000) (1018196437/5000000000) pt65.1 hd3.1 (by norm_num)) (imul_px (-113669411/2000000000) (113669411/2000000000) pt65.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4827874197/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2477168679/2500000000) := sin_encl2 _ (2797/2048) (iadd (4827874197/5000000000) (2477168679/2500000000) (imul_nn (488698163/500000000) (195809197/200000000) pt65.2 hd3.1 (by norm_num)) (imul_px (-59107433/5000000000) (59107433/5000000000) pt65.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (292922913/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (2604739929/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4827874197/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2477168679/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (642513519/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (163860283/1250000000) := imul_nn (642513519/10000000000) (163860283/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (2117945919/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2493359471/5000000000) := imul_nn (2117945919/5000000000) (2493359471/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (5279926499/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (6655948319/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1516663249/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9023746951/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2240944834748795607/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (11298299043134357/640000000000000) := imul_nn (2240944834748795607/128000000000000000) (11298299043134357/640000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (5181023/1048576) (5334433/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (10269/2048) (76705/1048576) (by norm_num) hx4
  have hc4r : (453141229/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (734115589/2000000000) := cos_encl2 _ (10269/2048) (isub (453141229/2000000000) (734115589/2000000000) (imul_nn (1482082989/5000000000) (92878691/312500000) pt68.1 hd4.1 (by norm_num)) (imul_nx (-698459833/10000000000) (698459833/10000000000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-1220691361/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9305153841/10000000000) := sin_encl2 _ (10269/2048) (iadd (-1220691361/1250000000) (-9305153841/10000000000) (imul_py (-9548115727/10000000000) (-4761284501/5000000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-217415161/10000000000) (217415161/10000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (453141229/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (734115589/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-1220691361/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (-9305153841/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (400523869/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (192911061/1250000000) := imul_nn (400523869/5000000000) (192911061/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (-2052950737/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (-3289867247/10000000000) := imul_px (-2052950737/5000000000) (-3289867247/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (6080974237/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (8199236807/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3477414771/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (716734963/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5203312770896428911/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (26233837972690337/1280000000000000) := imul_nn (5203312770896428911/256000000000000000) (26233837972690337/1280000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1547131/1048576) (1725573/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (799/512) (89221/1048576) (by norm_num) hx5
  have hc5r : (-93588921/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (476662897/5000000000) := cos_encl2 _ (799/512) (isub (-93588921/1250000000) (476662897/5000000000) (imul_nn (51060851/5000000000) (25623181/2500000000) pt71.1 hd5.1 (by norm_num)) (imul_px (-85083307/1000000000) (85083307/1000000000) pt71.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (9954556123/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (10008195627/10000000000) := sin_encl2 _ (799/512) (iadd (9954556123/10000000000) (10008195627/10000000000) (imul_nn (9963277001/10000000000) (9999474749/10000000000) pt71.2 hd5.1 (by norm_num)) (imul_px (-4360439/5000000000) (4360439/5000000000) pt71.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-93588921/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (476662897/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (9954556123/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (10008195627/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-273815713/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (174323239/5000000000) := imul_px (-273815713/10000000000) (174323239/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (372138119/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (1830078539/5000000000) := imul_nn (372138119/1250000000) (1830078539/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (1451789631/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1709576657/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (6454519723/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4697018391/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have e1 := imul_py (-400682029/1250000000) (-1451789631/10000000000) hM hS5 (by norm_num)
  have e2 := imul_nn (8151352447/1000000000) (59813593573/5000000000) hT hI5 (by norm_num)
  have e3 := icmul (-273815713/2000000000) (174323239/1000000000) (((5:ℕ)):ℝ) (by positivity) hr5 (by norm_num)
  have hPR : (76938989673/10000000000) ≤ PRe 5 σ t ∧ PRe 5 σ t ≤ (23983725981/2000000000) := iadd (76938989673/10000000000) (23983725981/2000000000) (iadd (39154034119/5000000000) (23635079503/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (36669030289/5000000000) (13606493901/1250000000) hT hS5 (by norm_num)
  have f2 := imul_py (-1761381897/5000000000) (-161362993/1000000000) hM hI5 (by norm_num)
  have f3 := icmul (372138119/250000000) (1830078539/1000000000) (((5:ℕ)):ℝ) (by positivity) hi5 (by norm_num)
  have hPI : (28325452559/5000000000) ≤ PIm 5 σ t ∧ PIm 5 σ t ≤ (48744595121/5000000000) := isub (28325452559/5000000000) (48744595121/5000000000) (isub (18737922627/2500000000) (56187357501/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-13074243/1000000000) (102680893/10000000000) hM hr5 (by norm_num)
  have u2 := imul_nn (7519515867/2000000000) (46609812791/10000000000) hT hi5 (by norm_num)
  have hY := iadd (7493367381/2000000000) (11678123421/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3486871971/10000000000) (2219897497/5000000000) hT hr5 (by norm_num)
  have v2 := imul_py (-274511781/2000000000) (-372138119/5000000000) hM hi5 (by norm_num)
  have hYI := isub (-2742595733/10000000000) (5812353899/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-9/32) (-5/32) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1624455566407/10000000000) (-199556903839/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (3233/1024) (815/128) hT h2s (by norm_num)
  have g1 := imul_nx (-5663607119/1000000000) (11120036479/2500000000) hw hr5 (by norm_num)
  have g2 := imul_nn (9399394833/10000000000) (5826226599/2500000000) hwi hi5 (by norm_num)
  have hZ := iadd (-47236676357/10000000000) (8473131539/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-871717993/5000000000) (2219897497/10000000000) hwi hr5 (by norm_num)
  have g4 := imul_py (-594576253929/10000000000) (-475281477299/10000000000) hw hi5 (by norm_num)
  have hZI := isub (473538041313/10000000000) (298398075713/5000000000) g3 g4 (by norm_num)
  have hPR2 : (52795464891/10000000000) ≤ PRe2 5 σ t ∧ PRe2 5 σ t ≤ (4092598493/400000000) := PRe2_encl 5 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (7704628607/1250000000) ≤ PIm2 5 σ t ∧ PIm2 5 σ t ≤ (108807090633/10000000000) := PIm2_encl 5 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (52795464891/10000000000)^2 ≤ PRe2 5 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (7704628607/1250000000)^2 ≤ PIm2 5 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 5 σ t (5/8) (3/4) (815/64) (383481/1048576) (52795464891/10000000000) (7704628607/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp5.2 hdR hdI (by norm_num)

end RB2_H_c2
end EM

#print axioms EM.RB2_H_c2.tile0
#print axioms EM.RB2_H_c2.tile1
#print axioms EM.RB2_H_c2.tile2
#print axioms EM.RB2_H_c2.tile3
#print axioms EM.RB2_H_c2.tile4
#print axioms EM.RB2_H_c2.tile5
#print axioms EM.RB2_H_c2.tile6
#print axioms EM.RB2_H_c2.tile7
#print axioms EM.RB2_H_c2.tile8
#print axioms EM.RB2_H_c2.tile9
