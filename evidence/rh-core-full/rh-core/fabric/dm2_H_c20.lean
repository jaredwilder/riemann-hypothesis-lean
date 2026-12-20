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
namespace RB2_H_c20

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

theorem pt0 : ((-2496776143/2500000000) ≤ Real.cos (3269/1024) ∧ Real.cos (3269/1024) ≤ (-9987104571/10000000000)) ∧ ((-507683251/10000000000) ≤ Real.sin (3269/1024) ∧ Real.sin (3269/1024) ≤ (-2030733/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 21 32 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 20 32 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-771599673/1000000000) ≤ Real.cos (2511/1024) ∧ Real.cos (2511/1024) ≤ (-7715996729/10000000000)) ∧ ((3180542189/5000000000) ≤ Real.sin (2511/1024) ∧ Real.sin (2511/1024) ≤ (6361084379/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 21 32 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 20 32 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((994846961/1000000000) ≤ Real.cos (13/128) ∧ Real.cos (13/128) ≤ (9948469611/10000000000)) ∧ ((1013879881/10000000000) ≤ Real.sin (13/128) ∧ Real.sin (13/128) ≤ (506939941/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 21 32 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 20 32 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-2499855519/2500000000) ≤ Real.cos (807/256) ∧ Real.cos (807/256) ≤ (-399976883/400000000)) ∧ ((-107508893/10000000000) ≤ Real.sin (807/256) ∧ Real.sin (807/256) ≤ (-26877223/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 21 32 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 20 32 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((401449411/500000000) ≤ Real.cos (1445/256) ∧ Real.cos (1445/256) ≤ (8028988221/10000000000)) ∧ ((-2980576629/5000000000) ≤ Real.sin (1445/256) ∧ Real.sin (1445/256) ≤ (-5961153257/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 21 32 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 20 32 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((509346549/5000000000) ≤ Real.cos (47/32) ∧ Real.cos (47/32) ≤ (1018693099/10000000000)) ∧ ((9947977903/10000000000) ≤ Real.sin (47/32) ∧ Real.sin (47/32) ≤ (621748619/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 21 32 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 20 32 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-9884167649/10000000000) ≤ Real.cos (3373/1024) ∧ Real.cos (3373/1024) ≤ (-308880239/312500000)) ∧ ((-1517639579/10000000000) ≤ Real.sin (3373/1024) ∧ Real.sin (3373/1024) ≤ (-758819789/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 21 32 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 20 32 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1907321107/10000000000) ≤ Real.cos (2511/512) ∧ Real.cos (2511/512) ≤ (476830277/2500000000)) ∧ ((-2454105313/2500000000) ≤ Real.sin (2511/512) ∧ Real.sin (2511/512) ≤ (-9816421251/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 21 32 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 20 32 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((4990540151/5000000000) ≤ Real.cos (63/1024) ∧ Real.cos (63/1024) ≤ (9981080303/10000000000)) ∧ ((153711581/2500000000) ≤ Real.sin (63/1024) ∧ Real.sin (63/1024) ≤ (24593853/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 21 32 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 20 32 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((2050732177/10000000000) ≤ Real.cos (1397/1024) ∧ Real.cos (1397/1024) ≤ (1025366089/5000000000)) ∧ ((9787466349/10000000000) ≤ Real.sin (1397/1024) ∧ Real.sin (1397/1024) ≤ (195749327/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (21/32) 21 32 (217363/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 20 32 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4997323129/5000000000) ≤ Real.cos (6501/2048) ∧ Real.cos (6501/2048) ≤ (-9994646257/10000000000)) ∧ ((-327179127/10000000000) ≤ Real.sin (6501/2048) ∧ Real.sin (6501/2048) ≤ (-163589563/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 22 32 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 21 32 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1505913303/2000000000) ≤ Real.cos (4963/2048) ∧ Real.cos (4963/2048) ≤ (-3764783257/5000000000)) ∧ ((3290350593/5000000000) ≤ Real.sin (4963/2048) ∧ Real.sin (4963/2048) ≤ (6580701187/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 22 32 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 21 32 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((4989460239/5000000000) ≤ Real.cos (133/2048) ∧ Real.cos (133/2048) ≤ (9978920479/10000000000)) ∧ ((648957687/10000000000) ≤ Real.sin (133/2048) ∧ Real.sin (133/2048) ≤ (81119711/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 22 32 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 21 32 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-9994966657/10000000000) ≤ Real.cos (6369/2048) ∧ Real.cos (6369/2048) ≤ (-78085677/78125000)) ∧ ((158620243/5000000000) ≤ Real.sin (6369/2048) ∧ Real.sin (6369/2048) ≤ (317240487/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 22 32 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((5:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5834733/16777216) :=
  rpow_hi 5 (by norm_num) (21/32) 21 32 (5834733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((3868875019/5000000000) ≤ Real.cos (11463/2048) ∧ Real.cos (11463/2048) ≤ (7737750039/10000000000)) ∧ ((-6334605303/10000000000) ≤ Real.sin (11463/2048) ∧ Real.sin (11463/2048) ≤ (-3167302651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 22 32 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((6:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1294191/4194304) :=
  rpow_hi 6 (by norm_num) (21/32) 21 32 (1294191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((763579647/5000000000) ≤ Real.cos (2903/2048) ∧ Real.cos (2903/2048) ≤ (305431859/2000000000)) ∧ ((4941350637/5000000000) ≤ Real.sin (2903/2048) ∧ Real.sin (2903/2048) ≤ (395308051/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 22 32 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((7:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (4678693/16777216) :=
  rpow_hi 7 (by norm_num) (21/32) 21 32 (4678693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4976172741/5000000000) ≤ Real.cos (3317/1024) ∧ Real.cos (3317/1024) ≤ (-9952345481/10000000000)) ∧ ((-975099701/10000000000) ≤ Real.sin (3317/1024) ∧ Real.sin (3317/1024) ≤ (-9750997/100000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 22 32 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((8:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2143075/8388608) :=
  rpow_hi 8 (by norm_num) (21/32) 21 32 (2143075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((1334035369/10000000000) ≤ Real.cos (9925/2048) ∧ Real.cos (9925/2048) ≤ (133403537/1000000000)) ∧ ((-396424721/400000000) ≤ Real.sin (9925/2048) ∧ Real.sin (9925/2048) ≤ (-1238827253/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 22 32 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((9:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (991833/4194304) :=
  rpow_hi 9 (by norm_num) (21/32) 21 32 (991833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 22 32 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp55 : (((10:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (231393/1048576) :=
  rpow_hi 10 (by norm_num) (21/32) 21 32 (231393/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt56 : ((-9999855279/10000000000) ≤ Real.cos (6445/2048) ∧ Real.cos (6445/2048) ≤ (-4999927639/5000000000)) ∧ ((-6724971/1250000000) ≤ Real.sin (6445/2048) ∧ Real.sin (6445/2048) ≤ (-53799767/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp57 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (23/32) 23 32 (10194231/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 22 32 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt59 : ((-904571257/1250000000) ≤ Real.cos (2437/1024) ∧ Real.cos (2437/1024) ≤ (-1447314011/2000000000)) ∧ ((3450798959/5000000000) ≤ Real.sin (2437/1024) ∧ Real.sin (2437/1024) ≤ (6901597919/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp60 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (23/32) 23 32 (3808543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 22 32 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt62 : ((9999472463/10000000000) ≤ Real.cos (12889/2048) ∧ Real.cos (12889/2048) ≤ (624967029/625000000)) ∧ ((51357717/5000000000) ≤ Real.sin (12889/2048) ∧ Real.sin (12889/2048) ≤ (20543087/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp63 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (23/32) 23 32 (6194255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 22 32 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt65 : ((-622140501/625000000) ≤ Real.cos (3119/1024) ∧ Real.cos (3119/1024) ≤ (-1990849603/2000000000)) ∧ ((191096463/2000000000) ≤ Real.sin (3119/1024) ∧ Real.sin (3119/1024) ≤ (238870579/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp66 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (23/32) 23 32 (5276367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 22 32 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt68 : ((7270244033/10000000000) ≤ Real.cos (5659/1024) ∧ Real.cos (5659/1024) ≤ (3635122017/5000000000)) ∧ ((-3433058101/5000000000) ≤ Real.sin (5659/1024) ∧ Real.sin (5659/1024) ≤ (-6866116201/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (23/32) 23 32 (4628321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 22 32 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((2284295679/10000000000) ≤ Real.cos (2745/2048) ∧ Real.cos (2745/2048) ≤ (892303/3906250)) ∧ ((9735604411/10000000000) ≤ Real.sin (2745/2048) ∧ Real.sin (2745/2048) ≤ (2433901103/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (23/32) 23 32 (4142909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 22 32 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((-999877793/1000000000) ≤ Real.cos (3233/1024) ∧ Real.cos (3233/1024) ≤ (-9998777929/10000000000)) ∧ ((-156332721/10000000000) ≤ Real.sin (3233/1024) ∧ Real.sin (3233/1024) ≤ (-1954159/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (23/32) 23 32 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 22 32 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((117177961/2500000000) ≤ Real.cos (9747/2048) ∧ Real.cos (9747/2048) ≤ (93742369/2000000000)) ∧ ((-9989009421/10000000000) ≤ Real.sin (9747/2048) ∧ Real.sin (9747/2048) ≤ (-499450471/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (23/32) 23 32 (3458261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 22 32 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 24 32 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((2:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2548559/4194304) :=
  rpow_hi 2 (by norm_num) (23/32) 23 32 (2548559/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 24 32 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((3:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (7617091/16777216) :=
  rpow_hi 3 (by norm_num) (23/32) 23 32 (7617091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 24 32 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((4:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1548565/4194304) :=
  rpow_hi 4 (by norm_num) (23/32) 23 32 (1548565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 24 32 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((5:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1319093/4194304) :=
  rpow_hi 5 (by norm_num) (23/32) 23 32 (1319093/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 24 32 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((6:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2314163/8388608) :=
  rpow_hi 6 (by norm_num) (23/32) 23 32 (2314163/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 24 32 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((7:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2071457/8388608) :=
  rpow_hi 7 (by norm_num) (23/32) 23 32 (2071457/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 24 32 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((8:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 8 (by norm_num) (23/32) 23 32 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((-9991384669/10000000000) ≤ Real.cos (6519/2048) ∧ Real.cos (6519/2048) ≤ (-2497846167/2500000000)) ∧ ((-41500893/1000000000) ≤ Real.sin (6519/2048) ∧ Real.sin (6519/2048) ≤ (-415008929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt95 : ((-3810996147/5000000000) ≤ Real.cos (39/16) ∧ Real.cos (39/16) ≤ (-7621992293/10000000000)) ∧ ((6473425173/10000000000) ≤ Real.sin (39/16) ∧ Real.sin (39/16) ≤ (3236712587/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt96 : ((4982581129/5000000000) ≤ Real.cos (171/2048) ∧ Real.cos (171/2048) ≤ (9965162259/10000000000)) ∧ ((833991107/10000000000) ≤ Real.sin (171/2048) ∧ Real.sin (171/2048) ≤ (208497777/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt97 : ((-999942399/1000000000) ≤ Real.cos (1603/512) ∧ Real.cos (1603/512) ≤ (-9999423989/10000000000)) ∧ ((4293229/400000000) ≤ Real.sin (1603/512) ∧ Real.sin (1603/512) ≤ (53665363/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt98 : ((1577416271/2000000000) ≤ Real.cos (1439/256) ∧ Real.cos (1439/256) ≤ (1971770339/2500000000)) ∧ ((-6147678237/10000000000) ≤ Real.sin (1439/256) ∧ Real.sin (1439/256) ≤ (-1536919559/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt99 : ((318941513/2500000000) ≤ Real.cos (2955/2048) ∧ Real.cos (2955/2048) ≤ (1275766053/10000000000)) ∧ ((9918287199/10000000000) ≤ Real.sin (2955/2048) ∧ Real.sin (2955/2048) ≤ (12397859/12500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt100 : ((-1984393113/2000000000) ≤ Real.cos (3345/1024) ∧ Real.cos (3345/1024) ≤ (-2480491391/2500000000)) ∧ ((-77927233/625000000) ≤ Real.sin (3345/1024) ∧ Real.sin (3345/1024) ≤ (-1246835727/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt101 : ((1623771509/10000000000) ≤ Real.cos (9985/2048) ∧ Real.cos (9985/2048) ≤ (162377151/1000000000)) ∧ ((-9867287677/10000000000) ≤ Real.sin (9985/2048) ∧ Real.sin (9985/2048) ≤ (-2466821919/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((4997631737/5000000000) ≤ Real.cos (12931/2048) ∧ Real.cos (12931/2048) ≤ (399810539/400000000)) ∧ ((19234173/625000000) ≤ Real.sin (12931/2048) ∧ Real.sin (12931/2048) ≤ (307746769/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (23/32) 23 32 (3206045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 22 32 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((590071151/2500000000) ≤ Real.cos (2729/2048) ∧ Real.cos (2729/2048) ≤ (472056921/2000000000)) ∧ ((9717461427/10000000000) ≤ Real.sin (2729/2048) ∧ Real.sin (2729/2048) ≤ (2429365357/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (23/32) 23 32 (2993771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((11:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3226731/16777216) :=
  rpow_hi 11 (by norm_num) (11/16) 22 32 (3226731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 24 32 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((9:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1729133/8388608) :=
  rpow_hi 9 (by norm_num) (23/32) 23 32 (1729133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt110 : ((-1995193219/2000000000) ≤ Real.cos (411/128) ∧ Real.cos (411/128) ≤ (-4987983047/5000000000)) ∧ ((-692892833/10000000000) ≤ Real.sin (411/128) ∧ Real.sin (411/128) ≤ (-21652901/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-1974005903/2500000000) ≤ Real.cos (5081/2048) ∧ Real.cos (5081/2048) ≤ (-7896023611/10000000000)) ∧ ((6136188647/10000000000) ≤ Real.sin (5081/2048) ∧ Real.sin (5081/2048) ≤ (767023581/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((1980935659/2000000000) ≤ Real.cos (283/2048) ∧ Real.cos (283/2048) ≤ (1238084787/1250000000)) ∧ ((1377442509/10000000000) ≤ Real.sin (283/2048) ∧ Real.sin (283/2048) ≤ (137744251/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((-1997218791/2000000000) ≤ Real.cos (3271/1024) ∧ Real.cos (3271/1024) ≤ (-4993046977/5000000000)) ∧ ((-527188333/10000000000) ≤ Real.sin (3271/1024) ∧ Real.sin (3271/1024) ≤ (-131797083/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt114 : ((32430541/39062500) ≤ Real.cos (11657/2048) ∧ Real.cos (11657/2048) ≤ (8302218497/10000000000)) ∧ ((-2787165587/5000000000) ≤ Real.sin (11657/2048) ∧ Real.sin (11657/2048) ≤ (-5574331173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt115 : ((126887447/2500000000) ≤ Real.cos (3113/2048) ∧ Real.cos (3113/2048) ≤ (507549789/10000000000)) ∧ ((4993555677/5000000000) ≤ Real.sin (3113/2048) ∧ Real.sin (3113/2048) ≤ (1997422271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt116 : ((-4892715741/5000000000) ≤ Real.cos (6859/2048) ∧ Real.cos (6859/2048) ≤ (-9785431481/10000000000)) ∧ ((-2060420037/10000000000) ≤ Real.sin (6859/2048) ∧ Real.sin (6859/2048) ≤ (-515105009/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt117 : ((98777511/400000000) ≤ Real.cos (5081/1024) ∧ Real.cos (5081/1024) ≤ (154339861/625000000)) ∧ ((-9690298091/10000000000) ≤ Real.sin (5081/1024) ∧ Real.sin (5081/1024) ≤ (-969029809/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt118 : ((4962793333/5000000000) ≤ Real.cos (125/1024) ∧ Real.cos (125/1024) ≤ (9925586667/10000000000)) ∧ ((1217673733/10000000000) ≤ Real.sin (125/1024) ∧ Real.sin (125/1024) ≤ (608836867/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt119 : ((712872247/5000000000) ≤ Real.cos (731/512) ∧ Real.cos (731/512) ≤ (285148899/2000000000)) ∧ ((4948920403/5000000000) ≤ Real.sin (731/512) ∧ Real.sin (731/512) ≤ (9897840807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt120 : ((-4332991039/5000000000) ≤ Real.cos (1341/512) ∧ Real.cos (1341/512) ≤ (-8665982077/10000000000)) ∧ ((2495032797/5000000000) ≤ Real.sin (1341/512) ∧ Real.sin (1341/512) ≤ (998013119/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (21/32) 21 32 (205299/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 20 32 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-8396120781/10000000000) ≤ Real.cos (3805/1024) ∧ Real.cos (3805/1024) ≤ (-419806039/500000000)) ∧ ((-5431864859/10000000000) ≤ Real.sin (3805/1024) ∧ Real.sin (3805/1024) ≤ (-2715932429/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (21/32) 21 32 (1558347/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 20 32 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-2490455171/2500000000) ≤ Real.cos (6613/2048) ∧ Real.cos (6613/2048) ≤ (-9961820683/10000000000)) ∧ ((-87299981/1000000000) ≤ Real.sin (6613/2048) ∧ Real.sin (6613/2048) ≤ (-872999809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (41/64) 41 64 (10761491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 40 64 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-1614476137/2000000000) ≤ Real.cos (5141/2048) ∧ Real.cos (5141/2048) ≤ (-2018095171/2500000000)) ∧ ((5902259743/10000000000) ≤ Real.sin (5141/2048) ∧ Real.sin (5141/2048) ≤ (184445617/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (41/64) 41 64 (4149865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 40 64 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((1230950657/1250000000) ≤ Real.cos (179/1024) ∧ Real.cos (179/1024) ≤ (9847605257/10000000000)) ∧ ((54348689/312500000) ≤ Real.sin (179/1024) ∧ Real.sin (179/1024) ≤ (1739158049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (41/64) 41 64 (1725699/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 40 64 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-9954696433/10000000000) ≤ Real.cos (6629/2048) ∧ Real.cos (6629/2048) ≤ (-622168527/625000000)) ∧ ((-9507991/100000000) ≤ Real.sin (6629/2048) ∧ Real.sin (6629/2048) ≤ (-950799099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (41/64) 41 64 (2991659/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 40 64 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((171136561/200000000) ≤ Real.cos (5877/1024) ∧ Real.cos (5877/1024) ≤ (8556828051/10000000000)) ∧ ((-64687583/125000000) ≤ Real.sin (5877/1024) ∧ Real.sin (5877/1024) ≤ (-5175006639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (41/64) 41 64 (665467/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 40 64 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-4927357/10000000000) ≤ Real.cos (1609/1024) ∧ Real.cos (1609/1024) ≤ (-1231839/2500000000)) ∧ ((4999999393/5000000000) ≤ Real.sin (1609/1024) ∧ Real.sin (1609/1024) ≤ (9999998787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (41/64) 41 64 (4823127/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 40 64 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-9658179309/10000000000) ≤ Real.cos (6971/2048) ∧ Real.cos (6971/2048) ≤ (-2414544827/2500000000)) ∧ ((-1296106907/5000000000) ≤ Real.sin (6971/2048) ∧ Real.sin (6971/2048) ≤ (-2592213813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (41/64) 41 64 (2213847/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 40 64 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((1514006381/5000000000) ≤ Real.cos (10281/2048) ∧ Real.cos (10281/2048) ≤ (3028012763/10000000000)) ∧ ((-595658573/625000000) ≤ Real.sin (10281/2048) ∧ Real.sin (10281/2048) ≤ (-9530537167/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (41/64) 41 64 (4105897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 40 64 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((4916858849/5000000000) ≤ Real.cos (187/1024) ∧ Real.cos (187/1024) ≤ (9833717699/10000000000)) ∧ ((1816038607/10000000000) ≤ Real.sin (187/1024) ∧ Real.sin (187/1024) ≤ (113502413/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (41/64) 41 64 (959477/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 40 64 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((399940643/5000000000) ≤ Real.cos (3053/2048) ∧ Real.cos (3053/2048) ≤ (799881287/10000000000)) ∧ ((4983979081/5000000000) ≤ Real.sin (3053/2048) ∧ Real.sin (3053/2048) ≤ (9967958163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (41/64) 41 64 (451323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 40 64 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 42 64 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((2:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1345187/2097152) :=
  rpow_hi 2 (by norm_num) (41/64) 41 64 (1345187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 42 64 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((3:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (8299735/16777216) :=
  rpow_hi 3 (by norm_num) (41/64) 41 64 (8299735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 42 64 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((4:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (6902801/16777216) :=
  rpow_hi 4 (by norm_num) (41/64) 41 64 (6902801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 42 64 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((5:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5983323/16777216) :=
  rpow_hi 5 (by norm_num) (41/64) 41 64 (5983323/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 42 64 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((6:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5323741/16777216) :=
  rpow_hi 6 (by norm_num) (41/64) 41 64 (5323741/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 42 64 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((7:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1205783/4194304) :=
  rpow_hi 7 (by norm_num) (41/64) 41 64 (1205783/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 42 64 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((8:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (4427699/16777216) :=
  rpow_hi 8 (by norm_num) (41/64) 41 64 (4427699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 42 64 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((9:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2052951/8388608) :=
  rpow_hi 9 (by norm_num) (41/64) 41 64 (2052951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 42 64 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((10:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3837913/16777216) :=
  rpow_hi 10 (by norm_num) (41/64) 41 64 (3837913/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (21/32) 42 64 (217363/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((11:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3610589/16777216) :=
  rpow_hi 11 (by norm_num) (41/64) 41 64 (3610589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (13985/1024) ≤ t) (h4 : t ≤ (3503/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13985/1024) ≤ t ∧ t ≤ (3503/256) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (969366332011781079/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1214047286752300751/128000000000000000) := imul_nn (969366332011781079/102400000000000000) (1214047286752300751/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (417229/131072) (419635/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3269/1024) (1203/131072) (by norm_num) hx2
  have hc2r : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9982024321/10000000000) := cos_encl2 _ (3269/1024) (isub (-9991764171/10000000000) (-9982024321/10000000000) (imul_py (-2496776143/2500000000) (-124833549/125000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4659599/10000000000) (4659599/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-207999303/5000000000) := sin_encl2 _ (3269/1024) (iadd (-599346511/10000000000) (-207999303/5000000000) (imul_py (-507683251/10000000000) (-253830933/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-4583163/500000000) (4583163/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9982024321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-207999303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6478858891/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3166923781/5000000000) := imul_px (-6478858891/10000000000) (-3166923781/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-77725643/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-4124401/156250000) := imul_px (-77725643/2000000000) (-4124401/156250000) hp2 hs2 (by norm_num)
  have hS2 : (3521141109/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1833076219/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-77725643/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-4124401/156250000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1536409285701048433/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3848438847207503497/256000000000000000) := imul_nn (1536409285701048433/102400000000000000) (3848438847207503497/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1278017/524288) (1293247/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2511/1024) (7615/524288) (by norm_num) hx3
  have hc3r : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-762279153/1000000000) := cos_encl2 _ (2511/1024) (isub (-1561677609/2000000000) (-762279153/1000000000) (imul_py (-771599673/1000000000) (-1543036569/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-18478263/2000000000) (18478263/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (809144383/1250000000) := sin_encl2 _ (2511/1024) (iadd (3124171363/5000000000) (809144383/1250000000) (imul_nn (6360413411/10000000000) (6361084379/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-22414137/2000000000) (22414137/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-762279153/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (809144383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1964855931/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3706833511/10000000000) := imul_px (-1964855931/5000000000) (-3706833511/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (243077/800000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1628865913/5000000000) := imul_nn (243077/800000) (1628865913/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-408570753/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-40681073/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (529966857/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1496885081/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (1938732664024862763/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (242809457350304617/12800000000000000) := imul_nn (1938732664024862763/102400000000000000) (242809457350304617/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (87229/1048576) (125763/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (13/128) (19267/1048576) (by norm_num) hx4
  have hc4r : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (996709909/1000000000) := cos_encl2 _ (13/128) (isub (9928160729/10000000000) (996709909/1000000000) (imul_nn (155418597/156250000) (9948469611/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18629479/10000000000) (18629479/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196677471/10000000000) := sin_encl2 _ (13/128) (iadd (415455569/5000000000) (1196677471/10000000000) (imul_nn (1013708727/10000000000) (506939941/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-182797589/10000000000) (182797589/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (996709909/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1196677471/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3997300509/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (838130099/2000000000) := imul_nn (3997300509/10000000000) (838130099/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (334543487/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (125785271/2500000000) := imul_nn (334543487/10000000000) (125785271/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (897182439/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2074984711/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (746094443/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1748455623/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (4501597841075568099/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (563786100725976997/25600000000000000) := imul_nn (4501597841075568099/204800000000000000) (563786100725976997/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1641493/524288) (1663979/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (807/256) (11243/524288) (by norm_num) hx5
  have hc5r : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9994817457/10000000000) := cos_encl2 _ (807/256) (isub (-2500431883/2500000000) (-9994817457/10000000000) (imul_py (-2499855519/2500000000) (-9997122913/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-144091/625000000) (144091/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53473321/5000000000) := sin_encl2 _ (807/256) (iadd (-321939707/10000000000) (53473321/5000000000) (imul_py (-107508893/10000000000) (-26871043/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-107215407/5000000000) (107215407/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9994817457/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (53473321/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-457223949/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3475966529/10000000000) := imul_px (-457223949/1250000000) (-3475966529/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-114979/9765625) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (39112097/10000000000) := imul_px (-114979/9765625) (39112097/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-17265459/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (674002893/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (716659819/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3536023343/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (5011551235428257437/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1255306684141798867/51200000000000000) := imul_nn (5011551235428257437/204800000000000000) (1255306684141798867/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2946973/524288) (2971747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1445/256) (12387/524288) (by norm_num) hx6
  have hc6r : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8169828381/10000000000) := cos_encl2 _ (1445/256) (isub (1577181431/2000000000) (8169828381/10000000000) (imul_nn (1605349463/2000000000) (8028988221/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-880251/62500000) (880251/62500000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5769793983/10000000000) := sin_encl2 _ (1445/256) (iadd (-1537712191/2500000000) (-5769793983/10000000000) (imul_py (-2980576629/5000000000) (-5959489489/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-94847753/5000000000) (94847753/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8169828381/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5769793983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2433266689/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (666512967/2500000000) := imul_nn (2433266689/10000000000) (666512967/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-2007200283/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-222540147/1250000000) := imul_px (-2007200283/10000000000) (-222540147/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2364204853/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3340054761/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (859438993/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1755702167/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (5442710686905098063/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1704130813035970653/64000000000000000) := imul_nn (5442710686905098063/204800000000000000) (1704130813035970653/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (756543/524288) (783553/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (47/32) (13505/524288) (by norm_num) hx7
  have hc7r : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1274940509/10000000000) := cos_encl2 _ (47/32) (isub (76210773/1000000000) (1274940509/10000000000) (imul_nn (50917757/500000000) (1018693099/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-25624741/1000000000) (25624741/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9974218159/10000000000) := sin_encl2 _ (47/32) (iadd (4959218671/5000000000) (9974218159/10000000000) (imul_nn (9944677597/10000000000) (621748619/625000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-5248051/2000000000) (5248051/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1274940509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9974218159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (212530153/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (7556729/200000000) := imul_nn (212530153/10000000000) (7556729/200000000) hp7 hc7 (by norm_num)
  have hi7 : (1382984929/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2955920809/10000000000) := imul_nn (1382984929/5000000000) (2955920809/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1288367503/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3717891211/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3625408851/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (73619109/156250000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (5816197992075886097/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7284283720507586681/256000000000000000) := imul_nn (5816197992075886097/204800000000000000) (7284283720507586681/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3425061/1048576) (3482843/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3373/1024) (28891/1048576) (by norm_num) hx8
  have hc8r : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7686407/7812500) := cos_encl2 _ (3373/1024) (isub (-9925982573/10000000000) (-7686407/7812500) (imul_py (-9884167649/10000000000) (-2470103971/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-10453731/2500000000) (10453731/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-622364479/5000000000) := sin_encl2 _ (3373/1024) (iadd (-1789974143/10000000000) (-622364479/5000000000) (imul_py (-1517639579/10000000000) (-758531761/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-68083641/2500000000) (68083641/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7686407/7812500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-622364479/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-676522851/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2513508219/10000000000) := imul_px (-676522851/2500000000) (-2513508219/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-487995381/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-39749509/1250000000) := imul_px (-487995381/10000000000) (-39749509/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-64678199/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (75273937/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (313741347/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (549203363/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1536409285701697337/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7696877694411899833/256000000000000000) := imul_nn (1536409285701697337/51200000000000000) (7696877694411899833/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5112069/1048576) (5172987/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2511/512) (30459/1048576) (by norm_num) hx9
  have hc9r : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2192468179/10000000000) := cos_encl2 _ (2511/512) (isub (202671169/1250000000) (2192468179/10000000000) (imul_nn (1906516423/10000000000) (476830277/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-285147071/10000000000) (285147071/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-487843799/500000000) := sin_encl2 _ (2511/512) (iadd (-9871825051/10000000000) (-487843799/500000000) (imul_py (-2454105313/2500000000) (-9812279779/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-55403799/10000000000) (55403799/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2192468179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-487843799/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (19170351/500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (555305561/10000000000) := imul_nn (19170351/500000000) (555305561/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-500064667/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-576804839/2500000000) := imul_px (-500064667/2000000000) (-576804839/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (127025311/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1759688553/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (127418027/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (521601887/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (644033050510172867/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4032977790380633907/128000000000000000) := imul_nn (644033050510172867/20480000000000000) (4032977790380633907/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (32501/1048576) (96523/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (63/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999925187/5000000000) := cos_encl2 _ (63/1024) (isub (311176851/312500000) (4999925187/5000000000) (imul_nn (9976429303/10000000000) (9981080303/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-18770071/10000000000) (18770071/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (919549429/10000000000) := sin_encl2 _ (63/1024) (iadd (38732089/1250000000) (919549429/10000000000) (imul_nn (76819977/1250000000) (24593853/400000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2380493/78125000) (2380493/78125000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4999925187/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (919549429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (439477831/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2371339483/10000000000) := imul_nn (439477831/2000000000) (2371339483/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (68377091/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (4361193/200000000) := imul_nn (68377091/10000000000) (4361193/200000000) hp10 hs10 (by norm_num)
  have hS10 : (2451439777/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1032757009/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (352733613/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1152233599/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (3353456539007211449/102400000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8399827140615818289/256000000000000000) := imul_nn (3353456539007211449/102400000000000000) (8399827140615818289/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1397343/1048576) (1463713/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1397/1024) (33185/1048576) (by norm_num) hx11
  have hc11r : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2360482803/10000000000) := cos_encl2 _ (1397/1024) (isub (173995457/1000000000) (2360482803/10000000000) (imul_nn (409941039/2000000000) (1025366089/5000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-495601/16000000) (495601/16000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9852367271/10000000000) := sin_encl2 _ (1397/1024) (iadd (9717663983/10000000000) (9852367271/10000000000) (imul_nn (1222820613/1250000000) (195749327/200000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-64900921/10000000000) (64900921/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (173995457/1000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (2360482803/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9717663983/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9852367271/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (36068129/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (527388551/10000000000) := imul_nn (36068129/1000000000) (527388551/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (50360217/250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2201255477/10000000000) := imul_nn (50360217/250000000) (2201255477/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2812121067/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4658416587/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1359937953/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (180228907/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1746906221/10000000000) (-120833327/1250000000) hM hS11 (by norm_num)
  have e2 := imul_nn (3714596147/1000000000) (12330895727/2000000000) hT hI11 (by norm_num)
  have e3 := icmul (396749419/1000000000) (5801274061/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (39366549439/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (103889197/15625000) := iadd (39366549439/10000000000) (103889197/15625000) (iadd (35399055249/10000000000) (60687812019/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38405774533/10000000000) (12748776019/2000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-422411501/2500000000) (-467478671/5000000000) hM hI11 (by norm_num)
  have f3 := icmul (553962387/250000000) (24213810247/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3781730407/2500000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (43275030619/10000000000) := isub (3781730407/2500000000) (43275030619/10000000000) (isub (62945171/16000000) (65433526099/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-197770707/10000000000) (-123984193/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (6877808933/2500000000) (3765135711/1250000000) hT hi11 (by norm_num)
  have hY := iadd (1092538601/400000000) (5999420299/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2462953047/5000000000) (7216570681/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-206367701/2500000000) (-692452983/10000000000) hM hi11 (by norm_num)
  have hYI := isub (5618359077/10000000000) (1608408297/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-63/256) (-55/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1874868316651/10000000000) (-933673405647/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (17071533203/5000000000) (42761230469/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-24719602121/2500000000) (-67351705677/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (6877808933/10000000000) (4706419639/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-92000599551/10000000000) (-57938866399/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1231476523/10000000000) (1127589169/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-412706415069/10000000000) (-94039990631/2500000000) hw hi11 (by norm_num)
  have hZI := isub (377391439047/10000000000) (414961593407/10000000000) g3 g4 (by norm_num)
  have hPR2 : (23671024451/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (26196711381/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6982463469/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (10902374879/2500000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (23671024451/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6982463469/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (5/8) (21/32) (3503/256) (3748433/16777216) (23671024451/10000000000) (6982463469/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (6979/512) ≤ t) (h4 : t ≤ (13985/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6979/512) ≤ t ∧ t ≤ (13985/1024) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (2418737086560679353/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (969366332014326349/102400000000000000) := imul_nn (2418737086560679353/256000000000000000) (969366332014326349/102400000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3318749/1048576) (3338275/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6501/2048) (9763/1048576) (by norm_num) hx2
  have hc2r : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4995583383/5000000000) := cos_encl2 _ (6501/2048) (isub (-9997692533/10000000000) (-4995583383/5000000000) (imul_py (-4997323129/5000000000) (-9994213041/10000000000) pt30.1 hd2.1 (by norm_num)) (imul_nx (-121851/400000000) (121851/400000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-234107567/10000000000) := sin_encl2 _ (6501/2048) (iadd (-52529563/1250000000) (-234107567/10000000000) (imul_py (-327179127/10000000000) (-20447809/625000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-93057377/10000000000) (93057377/10000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9997692533/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4995583383/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-52529563/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-234107567/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-317189621/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3101901417/5000000000) := imul_px (-317189621/500000000) (-3101901417/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-66662711/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-72682061/5000000000) := imul_px (-66662711/2500000000) (-72682061/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (182810379/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1898098583/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-66662711/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-72682061/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (3833607581304117631/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3072818571407190203/204800000000000000) := imul_nn (3833607581304117631/256000000000000000) (3072818571407190203/204800000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (631415/262144) (639113/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (4963/2048) (3849/262144) (by norm_num) hx3
  have hc3r : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3716065983/5000000000) := cos_encl2 _ (4963/2048) (isub (-1906547359/2500000000) (-3716065983/5000000000) (imul_py (-1505913303/2000000000) (-7528754887/10000000000) pt33.1 hd3.1 (by norm_num)) (imul_px (-96622921/10000000000) (96622921/10000000000) pt33.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6691256079/10000000000) := sin_encl2 _ (4963/2048) (iadd (6469436947/10000000000) (6691256079/10000000000) (imul_nn (6579991839/10000000000) (6580701187/10000000000) pt33.2 hd3.1 (by norm_num)) (imul_nx (-27638723/2500000000) (27638723/2500000000) pt33.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1906547359/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-3716065983/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6469436947/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6691256079/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3708488129/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-698429253/2000000000) := imul_px (-3708488129/10000000000) (-698429253/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (3039803407/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (406730713/1250000000) := imul_nn (3039803407/10000000000) (406730713/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-52280549/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (304050901/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2773152563/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1554240791/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (4837474173124603941/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (193873266402741083/10240000000000000) := imul_nn (4837474173124603941/256000000000000000) (193873266402741083/10240000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (48757/1048576) (87435/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (133/2048) (19339/1048576) (by norm_num) hx4
  have hc4r : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497722319/2500000000) := cos_encl2 _ (133/2048) (isub (2491313631/2500000000) (2497722319/2500000000) (imul_nn (9977223321/10000000000) (9978920479/10000000000) pt36.1 hd4.1 (by norm_num)) (imul_px (-11968797/10000000000) (11968797/10000000000) pt36.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (832999993/10000000000) := sin_encl2 _ (133/2048) (iadd (464805011/10000000000) (832999993/10000000000) (imul_nn (162211829/2500000000) (81119711/1250000000) pt36.2 hd4.1 (by norm_num)) (imul_px (-36808461/2000000000) (36808461/2000000000) pt36.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (2491313631/2500000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2497722319/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (464805011/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (832999993/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3842129643/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4022559409/10000000000) := imul_nn (3842129643/10000000000) (4022559409/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (179206773/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (83846189/2500000000) := imul_nn (179206773/10000000000) (83846189/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (1894924547/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (432661031/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (369044917/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1721933169/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (11232267190871072493/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (450159784108066703/20480000000000000) := imul_nn (11232267190871072493/512000000000000000) (450159784108066703/20480000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3238489/1048576) (3283367/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6369/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9985889327/10000000000) := cos_encl2 _ (6369/2048) (isub (-2000351089/2000000000) (-9985889327/10000000000) (imul_py (-9994966657/10000000000) (-1998535623/2000000000) pt39.1 hd5.1 (by norm_num)) (imul_px (-1697197/2500000000) (1697197/2500000000) pt39.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (132781939/2500000000) := sin_encl2 _ (6369/2048) (iadd (51640289/5000000000) (132781939/2500000000) (imul_nn (317167847/10000000000) (317240487/10000000000) pt39.2 hd5.1 (by norm_num)) (imul_nx (-213887269/10000000000) (213887269/10000000000) pt39.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2000351089/2000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9985889327/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (51640289/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (132781939/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1739191191/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-660502869/2000000000) := imul_px (-1739191191/5000000000) (-660502869/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (8539189/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (92357059/5000000000) := imul_nn (8539189/2500000000) (92357059/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (38933339/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (204819193/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (746629023/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (453572557/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (12504689335736077459/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1002310247086671833/40960000000000000) := imul_nn (12504689335736077459/512000000000000000) (1002310247086671833/40960000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5844157/1048576) (5893955/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11463/2048) (24899/1048576) (by norm_num) hx6
  have hc6r : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7888168643/10000000000) := cos_encl2 _ (11463/2048) (isub (3792574983/5000000000) (7888168643/10000000000) (imul_nn (773556857/1000000000) (7737750039/10000000000) pt42.1 hd6.1 (by norm_num)) (imul_nx (-37604651/2500000000) (37604651/2500000000) pt42.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6149082387/10000000000) := sin_encl2 _ (11463/2048) (iadd (-1629585583/2500000000) (-6149082387/10000000000) (imul_py (-6334605303/10000000000) (-791602427/1250000000) pt42.2 hd6.1 (by norm_num)) (imul_px (-183737029/10000000000) (183737029/10000000000) pt42.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (3792574983/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7888168643/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1629585583/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6149082387/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2213018243/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2433966843/10000000000) := imul_nn (2213018243/10000000000) (2433966843/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2011294361/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-22425449/125000000) := imul_px (-2011294361/10000000000) (-22425449/125000000) hp6 hs6 (by norm_num)
  have hS6 : (504896991/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (432257851/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (975221731/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (229318067/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (13580506930250511041/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1360677671727550647/51200000000000000) := imul_nn (13580506930250511041/512000000000000000) (1360677671727550647/51200000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (729643/524288) (756693/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (2903/2048) (13525/524288) (by norm_num) hx7
  have hc7r : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (111381391/625000000) := cos_encl2 _ (2903/2048) (isub (635854093/5000000000) (111381391/625000000) (imul_nn (1526651147/10000000000) (305431859/2000000000) pt45.1 hd7.1 (by norm_num)) (imul_px (-254942961/10000000000) (254942961/10000000000) pt45.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480524309/2500000000) := sin_encl2 _ (2903/2048) (iadd (1968003389/2000000000) (2480524309/2500000000) (imul_nn (4939706453/5000000000) (395308051/400000000) pt45.2 hd7.1 (by norm_num)) (imul_px (-39395961/10000000000) (39395961/10000000000) pt45.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (635854093/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (111381391/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1968003389/2000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2480524309/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (83430017/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (248489063/5000000000) := imul_nn (83430017/2500000000) (248489063/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (645551229/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2766993457/10000000000) := imul_nn (645551229/2500000000) (2766993457/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2858205023/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1977520467/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3557426647/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4601537993/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (14512422519377050079/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (5816197992080993419/204800000000000000) := imul_nn (14512422519377050079/512000000000000000) (5816197992080993419/204800000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3367849/1048576) (3425367/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3317/1024) (28759/1048576) (by norm_num) hx8
  have hc8r : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2480464623/2500000000) := cos_encl2 _ (3317/1024) (isub (-9979089269/10000000000) (-2480464623/2500000000) (imul_py (-4976172741/5000000000) (-9948602279/10000000000) pt48.1 hd8.1 (by norm_num)) (imul_nx (-26743787/10000000000) (26743787/10000000000) pt48.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-350886381/5000000000) := sin_encl2 _ (3317/1024) (iadd (-1248059891/10000000000) (-350886381/5000000000) (imul_py (-975099701/10000000000) (-121841619/1250000000) pt48.2 hd8.1 (by norm_num)) (imul_nx (-27296019/1000000000) (27296019/1000000000) pt48.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9979089269/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2480464623/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1248059891/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-350886381/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-101976093/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2375299717/10000000000) := imul_px (-101976093/400000000) (-2375299717/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-79711853/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-168004879/10000000000) := imul_px (-79711853/2500000000) (-168004879/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (154401349/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1579741217/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (647715847/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2216766557/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp52 rp53 h1 h2
  have hx9r : (3833607581305736759/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (6145637142811899467/204800000000000000) := imul_nn (3833607581305736759/128000000000000000) (6145637142811899467/204800000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5051121/1048576) (5112079/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9925/2048) (30479/1048576) (by norm_num) hx9
  have hc9r : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (101381731/625000000) := cos_encl2 _ (9925/2048) (isub (261349871/2500000000) (101381731/625000000) (imul_nn (133347181/1000000000) (133403537/1000000000) pt51.1 hd9.1 (by norm_num)) (imul_nx (-144036163/5000000000) (144036163/5000000000) pt51.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-493382743/500000000) := sin_encl2 _ (9925/2048) (iadd (-2487348621/2500000000) (-493382743/500000000) (imul_py (-396424721/400000000) (-9906431319/10000000000) pt51.2 hd9.1 (by norm_num)) (imul_px (-38776459/10000000000) (38776459/10000000000) pt51.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (261349871/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (101381731/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2487348621/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-493382743/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (230802379/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (191791051/5000000000) := imul_nn (230802379/10000000000) (191791051/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-588186847/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-435714433/2000000000) := imul_px (-588186847/2500000000) (-435714433/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (539605077/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1963323319/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (885831847/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2254960949/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-674892391/10000000000) (-84313293/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (1509331167/1250000000) (30796512571/10000000000) hT hI9 (by norm_num)
  have e3 := icmul (2077221411/10000000000) (1726119459/5000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (3369244589/2500000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (34080124903/10000000000) := iadd (3369244589/2500000000) (34080124903/10000000000) (iadd (2279951389/2000000000) (6125577197/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3677640461/5000000000) (3351693923/1250000000) hT hS9 (by norm_num)
  have f2 := imul_py (-775142827/10000000000) (-69205613/2500000000) hM hI9 (by norm_num)
  have f3 := icmul (-5293681623/2500000000) (-3921429897/2000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (27239252859/10000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (48763420703/10000000000) := isub (27239252859/10000000000) (48763420703/10000000000) (isub (3816051687/5000000000) (27588694211/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-32964087/2500000000) (-72125743/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-32132004123/10000000000) (-29695810819/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-32263860471/10000000000) (-14883968281/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3146034771/10000000000) (5238667673/10000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (680803801/10000000000) (161751383/2000000000) hM hi9 (by norm_num)
  have hYI := isub (73039933/312500000) (71216623/156250000) v1 v2 (by norm_num)
  have hm := imul_py (-121/512) (-105/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-373512331009/2000000000) (-93002702713/500000000) hm hsq (by norm_num)
  have hwi := imul_nn (21298217773/5000000000) (5121459961/1000000000) hT h2s (by norm_num)
  have g1 := imul_py (-35818161263/5000000000) (-42930490079/10000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-6024750773/5000000000) (-115999261/125000000) hwi hi9 (by norm_num)
  have hZ := iadd (-10460728009/1250000000) (-52210430959/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (491567933/5000000000) (982250189/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (1013065497/25000000) (54923760073/1250000000) hw hi9 (by norm_num)
  have hZI := isub (-219203472359/5000000000) (-201630849211/5000000000) g3 g4 (by norm_num)
  have hPR2 : (5517215579/2000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (49728625223/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (261262467/125000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (1096521929/250000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5517215579/2000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (261262467/125000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (21/32) (11/16) (13985/1024) (991833/4194304) (5517215579/2000000000) (261262467/125000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (13985/1024) ≤ t) (h4 : t ≤ (3503/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (13985/1024) ≤ t ∧ t ≤ (3503/256) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp31 rp32 h1 h2
  have hx2r : (969366332011781079/102400000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1214047286752300751/128000000000000000) := imul_nn (969366332011781079/102400000000000000) (1214047286752300751/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (417229/131072) (419635/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3269/1024) (1203/131072) (by norm_num) hx2
  have hc2r : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9982024321/10000000000) := cos_encl2 _ (3269/1024) (isub (-9991764171/10000000000) (-9982024321/10000000000) (imul_py (-2496776143/2500000000) (-124833549/125000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4659599/10000000000) (4659599/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-207999303/5000000000) := sin_encl2 _ (3269/1024) (iadd (-599346511/10000000000) (-207999303/5000000000) (imul_py (-507683251/10000000000) (-253830933/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-4583163/500000000) (4583163/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9991764171/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9982024321/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-599346511/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-207999303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6340030723/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6198126027/10000000000) := imul_px (-6340030723/10000000000) (-6198126027/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-380300739/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-516611/20000000) := imul_px (-380300739/10000000000) (-516611/20000000) hp2 hs2 (by norm_num)
  have hS2 : (3659969277/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3801873973/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-380300739/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-516611/20000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp34 rp35 h1 h2
  have hx3r : (1536409285701048433/102400000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3848438847207503497/256000000000000000) := imul_nn (1536409285701048433/102400000000000000) (3848438847207503497/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1278017/524288) (1293247/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (2511/1024) (7615/524288) (by norm_num) hx3
  have hc3r : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-762279153/1000000000) := cos_encl2 _ (2511/1024) (isub (-1561677609/2000000000) (-762279153/1000000000) (imul_py (-771599673/1000000000) (-1543036569/2000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-18478263/2000000000) (18478263/2000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (809144383/1250000000) := sin_encl2 _ (2511/1024) (iadd (3124171363/5000000000) (809144383/1250000000) (imul_nn (6360413411/10000000000) (6361084379/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-22414137/2000000000) (22414137/2000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1561677609/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-762279153/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (3124171363/5000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (809144383/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3797088259/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3581731741/10000000000) := imul_px (-3797088259/10000000000) (-3581731741/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (587183511/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (786946709/2500000000) := imul_nn (587183511/2000000000) (786946709/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-68559491/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (27517779/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (159726051/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (361185167/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp37 rp38 h1 h2
  have hx4r : (1938732664024862763/102400000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (242809457350304617/12800000000000000) := imul_nn (1938732664024862763/102400000000000000) (242809457350304617/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (87229/1048576) (125763/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (13/128) (19267/1048576) (by norm_num) hx4
  have hc4r : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (996709909/1000000000) := cos_encl2 _ (13/128) (isub (9928160729/10000000000) (996709909/1000000000) (imul_nn (155418597/156250000) (9948469611/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-18629479/10000000000) (18629479/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1196677471/10000000000) := sin_encl2 _ (13/128) (iadd (415455569/5000000000) (1196677471/10000000000) (imul_nn (1013708727/10000000000) (506939941/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-182797589/10000000000) (182797589/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9928160729/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (996709909/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (415455569/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1196677471/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1913914017/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4012980939/10000000000) := imul_nn (1913914017/5000000000) (4012980939/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (320359937/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (240904793/5000000000) := imul_nn (320359937/10000000000) (240904793/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (922677263/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4233123171/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2875976753/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1685645461/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp40 rp41 h1 h2
  have hx5r : (4501597841075568099/204800000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (563786100725976997/25600000000000000) := imul_nn (4501597841075568099/204800000000000000) (563786100725976997/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1641493/524288) (1663979/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (807/256) (11243/524288) (by norm_num) hx5
  have hc5r : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9994817457/10000000000) := cos_encl2 _ (807/256) (isub (-2500431883/2500000000) (-9994817457/10000000000) (imul_py (-2499855519/2500000000) (-9997122913/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-144091/625000000) (144091/625000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (53473321/5000000000) := sin_encl2 _ (807/256) (iadd (-321939707/10000000000) (53473321/5000000000) (imul_py (-107508893/10000000000) (-26871043/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-107215407/5000000000) (107215407/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2500431883/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9994817457/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-321939707/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (53473321/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-139134907/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3305467039/10000000000) := imul_px (-139134907/400000000) (-3305467039/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-55981643/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (37193603/10000000000) := imul_px (-55981643/5000000000) (37193603/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (212336377/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (231914033/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2764013467/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (136339381/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp43 rp44 h1 h2
  have hx6r : (5011551235428257437/204800000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1255306684141798867/51200000000000000) := imul_nn (5011551235428257437/204800000000000000) (1255306684141798867/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2946973/524288) (2971747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (1445/256) (12387/524288) (by norm_num) hx6
  have hc6r : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8169828381/10000000000) := cos_encl2 _ (1445/256) (isub (1577181431/2000000000) (8169828381/10000000000) (imul_nn (1605349463/2000000000) (8028988221/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-880251/62500000) (880251/62500000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5769793983/10000000000) := sin_encl2 _ (1445/256) (iadd (-1537712191/2500000000) (-5769793983/10000000000) (imul_py (-2980576629/5000000000) (-5959489489/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-94847753/5000000000) (94847753/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1577181431/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8169828381/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1537712191/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5769793983/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (460153233/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2520875541/10000000000) := imul_nn (460153233/2000000000) (2520875541/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1897900847/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1683375991/10000000000) := imul_px (-1897900847/10000000000) (-1683375991/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1256551271/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3448531673/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (43305631/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (862554267/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp46 rp47 h1 h2
  have hx7r : (5442710686905098063/204800000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1704130813035970653/64000000000000000) := imul_nn (5442710686905098063/204800000000000000) (1704130813035970653/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (756543/524288) (783553/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (47/32) (13505/524288) (by norm_num) hx7
  have hc7r : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1274940509/10000000000) := cos_encl2 _ (47/32) (isub (76210773/1000000000) (1274940509/10000000000) (imul_nn (50917757/500000000) (1018693099/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-25624741/1000000000) (25624741/1000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9974218159/10000000000) := sin_encl2 _ (47/32) (iadd (4959218671/5000000000) (9974218159/10000000000) (imul_nn (9944677597/10000000000) (621748619/625000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-5248051/2000000000) (5248051/2000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (76210773/1000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1274940509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4959218671/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9974218159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (39998271/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (355544999/10000000000) := imul_nn (39998271/2000000000) (355544999/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1301391949/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1390764257/5000000000) := imul_nn (1301391949/5000000000) (1390764257/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2713093897/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (29719349/78125000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1734448259/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (563329631/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp49 rp50 h1 h2
  have hx8r : (5816197992075886097/204800000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7284283720507586681/256000000000000000) := imul_nn (5816197992075886097/204800000000000000) (7284283720507586681/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3425061/1048576) (3482843/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3373/1024) (28891/1048576) (by norm_num) hx8
  have hc8r : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7686407/7812500) := cos_encl2 _ (3373/1024) (isub (-9925982573/10000000000) (-7686407/7812500) (imul_py (-9884167649/10000000000) (-2470103971/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-10453731/2500000000) (10453731/2500000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-622364479/5000000000) := sin_encl2 _ (3373/1024) (iadd (-1789974143/10000000000) (-622364479/5000000000) (imul_py (-1517639579/10000000000) (-758531761/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-68083641/2500000000) (68083641/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9925982573/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-7686407/7812500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1789974143/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-622364479/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2535834921/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2355367807/10000000000) := imul_px (-2535834921/10000000000) (-2355367807/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-457292657/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-74497241/2500000000) := imul_px (-457292657/10000000000) (-74497241/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (5539343/312500000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (289741773/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (3011603861/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1052162021/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp52 rp53 h1 h2
  have hx9r : (1536409285701697337/51200000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7696877694411899833/256000000000000000) := imul_nn (1536409285701697337/51200000000000000) (7696877694411899833/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5112069/1048576) (5172987/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2511/512) (30459/1048576) (by norm_num) hx9
  have hc9r : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2192468179/10000000000) := cos_encl2 _ (2511/512) (isub (202671169/1250000000) (2192468179/10000000000) (imul_nn (1906516423/10000000000) (476830277/2500000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-285147071/10000000000) (285147071/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-487843799/500000000) := sin_encl2 _ (2511/512) (iadd (-9871825051/10000000000) (-487843799/500000000) (imul_py (-2454105313/2500000000) (-9812279779/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-55403799/10000000000) (55403799/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (202671169/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2192468179/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9871825051/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-487843799/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (715929/20000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (129614013/2500000000) := imul_nn (715929/20000000) (129614013/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-466880887/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2154114501/10000000000) := imul_px (-466880887/2000000000) (-2154114501/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (133805869/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1967164917/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (338599713/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2054533583/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp54 rp55 h1 h2
  have hx10r : (644033050510172867/20480000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4032977790380633907/128000000000000000) := imul_nn (644033050510172867/20480000000000000) (4032977790380633907/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (32501/1048576) (96523/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (63/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4999925187/5000000000) := cos_encl2 _ (63/1024) (isub (311176851/312500000) (4999925187/5000000000) (imul_nn (9976429303/10000000000) (9981080303/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-18770071/10000000000) (18770071/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (919549429/10000000000) := sin_encl2 _ (63/1024) (iadd (38732089/1250000000) (919549429/10000000000) (imul_nn (76819977/1250000000) (24593853/400000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-2380493/78125000) (2380493/78125000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (311176851/312500000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4999925187/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (38732089/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (919549429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1022414441/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2206702593/10000000000) := imul_nn (1022414441/5000000000) (2206702593/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (3976863/625000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (25365031/1250000000) := imul_nn (3976863/625000000) (25365031/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1290026179/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (417386751/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (370414617/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2257453831/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1434766957/10000000000) (-806266361/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (2529418173/2500000000) (30890081133/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (1022414441/500000000) (2206702593/1000000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (5826238911/2000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (26075420351/5000000000) := iadd (5826238911/2000000000) (26075420351/5000000000) (iadd (1736581147/2000000000) (7520953693/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (8809089899/2500000000) (28556753687/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-155199951/2000000000) (-46301827/2000000000) hM hI10 (by norm_num)
  have f3 := icmul (3976863/62500000) (25365031/125000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (33438666251/10000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (57253209049/10000000000) := isub (33438666251/10000000000) (57253209049/10000000000) (isub (35467868731/10000000000) (57889507129/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-758554017/10000000000) (-25560361/400000000) hM hr10 (by norm_num)
  have u2 := imul_nn (869006703/10000000000) (1388339119/5000000000) hT hi10 (by norm_num)
  have hY := iadd (55226343/5000000000) (2137669213/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (27926691323/10000000000) (3019562181/1000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-17438459/2500000000) (-3976863/2000000000) hM hi10 (by norm_num)
  have hYI := isub (13973287819/5000000000) (15132687823/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-121/512) (-105/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1874770660401/10000000000) (-466812288761/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (42678833007/10000000000) (51313476563/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-413706127759/10000000000) (-95455125053/2500000000) hw hr10 (by norm_num)
  have g2 := imul_nn (135782297/5000000000) (1041254339/10000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-82686912633/2000000000) (-380779245873/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (4363545519/5000000000) (11323358179/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-594420199/156250000) (-5940635261/5000000000) hw hi10 (by norm_num)
  have hZI := isub (515209039/250000000) (9873250183/2000000000) g3 g4 (by norm_num)
  have hPR2 : (24617071921/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (48922453977/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9238857387/5000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (8738261331/2000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (24617071921/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9238857387/5000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (21/32) (11/16) (3503/256) (231393/1048576) (24617071921/10000000000) (9238857387/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (869/64) ≤ t) (h4 : t ≤ (6979/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (869/64) ≤ t ∧ t ≤ (6979/512) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2r : (301172449952891583/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2418737086567030243/256000000000000000) := imul_nn (301172449952891583/32000000000000000) (2418737086567030243/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (820105/262144) (829815/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6445/2048) (4855/262144) (by norm_num) hx2
  have hc2r : (-1000085167/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4998571947/5000000000) := cos_encl2 _ (6445/2048) (isub (-1000085167/1000000000) (-4998571947/5000000000) (imul_py (-9999855279/10000000000) (-1999628057/2000000000) pt56.1 hd2.1 (by norm_num)) (imul_nx (-996391/10000000000) (996391/10000000000) pt56.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-746877/31250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (32852583/2500000000) := sin_encl2 _ (6445/2048) (iadd (-746877/31250000) (32852583/2500000000) (imul_py (-6724971/1250000000) (-2689527/500000000) pt56.2 hd2.1 (by norm_num)) (imul_nx (-23150109/1250000000) (23150109/1250000000) pt56.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1000085167/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4998571947/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-746877/31250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (32852583/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6209819451/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6074499737/10000000000) := imul_px (-6209819451/10000000000) (-6074499737/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-37100611/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (16319299/2000000000) := imul_px (-37100611/2500000000) (16319299/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3790180549/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3925500263/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-37100611/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (16319299/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp60 rp61 h1 h2
  have hx3r : (477347039425888841/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7667215162620944021/512000000000000000) := imul_nn (477347039425888841/32000000000000000) (7667215162620944021/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2464911/1048576) (2526065/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2437/1024) (30577/1048576) (by norm_num) hx3
  have hc3r : (-74378241/100000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7032239257/10000000000) := cos_encl2 _ (2437/1024) (isub (-74378241/100000000) (-7032239257/10000000000) (imul_py (-904571257/1250000000) (-7233493301/10000000000) pt59.1 hd3.1 (by norm_num)) (imul_px (-50313511/2500000000) (50313511/2500000000) pt59.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (417977599/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3556309959/5000000000) := sin_encl2 _ (2437/1024) (iadd (417977599/625000000) (3556309959/5000000000) (imul_nn (6898663583/10000000000) (6901597919/10000000000) pt59.2 hd3.1 (by norm_num)) (imul_nx (-211021999/10000000000) (211021999/10000000000) pt59.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74378241/100000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7032239257/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (417977599/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3556309959/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3494823053/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3192733001/10000000000) := imul_px (-3494823053/10000000000) (-3192733001/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1518140467/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3342018811/10000000000) := imul_nn (1518140467/5000000000) (3342018811/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (36919687/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (366383631/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (288787849/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1711807653/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp63 rp64 h1 h2
  have hx4r : (602344899906187251/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (483747417313096181/25600000000000000) := imul_nn (602344899906187251/32000000000000000) (483747417313096181/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6560833/1048576) (6637503/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12889/2048) (38335/1048576) (by norm_num) hx4
  have hc4r : (9989034789/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10003227649/10000000000) := cos_encl2 _ (12889/2048) (isub (9989034789/10000000000) (10003227649/10000000000) (imul_nn (4996394987/5000000000) (624967029/625000000) pt62.1 hd4.1 (by norm_num)) (imul_px (-751037/2000000000) (751037/2000000000) pt62.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-262924973/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (234143599/5000000000) := sin_encl2 _ (12889/2048) (iadd (-262924973/10000000000) (234143599/5000000000) (imul_nn (10264679/1000000000) (20543087/2000000000) pt62.2 hd4.1 (by norm_num)) (imul_px (-365571763/10000000000) (365571763/10000000000) pt62.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9989034789/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10003227649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-262924973/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (234143599/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3688015263/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3856773261/10000000000) := imul_nn (3688015263/10000000000) (3856773261/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-50685741/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (4513737/250000000) := imul_px (-50685741/5000000000) (4513737/250000000) hp4 hs4 (by norm_num)
  have hS4 : (3983372759/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4589540523/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (10884793/39062500) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1802082393/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp66 rp67 h1 h2
  have hx5r : (1398601545904422123/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1123226719088379521/51200000000000000) := imul_nn (1398601545904422123/64000000000000000) (1123226719088379521/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (98413/32768) (101203/32768) hx5r (by norm_num)
  have hd5 := dtrig _ (3119/1024) (1395/32768) (by norm_num) hx5
  have hc5r : (-999492483/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396182031/400000000) := cos_encl2 _ (3119/1024) (isub (-999492483/1000000000) (-396182031/400000000) (imul_py (-622140501/625000000) (-9945227589/10000000000) pt65.1 hd5.1 (by norm_num)) (imul_px (-20338407/5000000000) (20338407/5000000000) pt65.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (265422003/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1379254777/10000000000) := sin_encl2 _ (3119/1024) (iadd (265422003/5000000000) (1379254777/10000000000) (imul_nn (954616467/10000000000) (238870579/2500000000) pt65.2 hd5.1 (by norm_num)) (imul_nx (-423772461/10000000000) (423772461/10000000000) pt65.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-999492483/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-396182031/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (265422003/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1379254777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3305505529/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3114941409/10000000000) := imul_px (-3305505529/10000000000) (-3114941409/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (83474153/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (456144931/10000000000) := imul_nn (83474153/5000000000) (456144931/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (67786723/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (737299557/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1476727657/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (4060309717/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp69 rp70 h1 h2
  have hx6r : (1557038978758368149/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2500937867149761431/102400000000000000) := imul_nn (1557038978758368149/64000000000000000) (2500937867149761431/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (89769/16384) (91319/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (5659/1024) (775/16384) (by norm_num) hx6
  have hc6r : (6937327719/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7595026753/10000000000) := cos_encl2 _ (5659/1024) (isub (6937327719/10000000000) (7595026753/10000000000) (imul_nn (3631055219/5000000000) (3635122017/5000000000) pt68.1 hd6.1 (by norm_num)) (imul_nx (-324782719/10000000000) (324782719/10000000000) pt68.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-288400603/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6514535851/10000000000) := sin_encl2 _ (5659/1024) (iadd (-288400603/400000000) (-6514535851/10000000000) (imul_py (-3433058101/5000000000) (-1714608681/2500000000) pt68.2 hd6.1 (by norm_num)) (imul_px (-343898873/10000000000) (343898873/10000000000) pt68.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6937327719/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7595026753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-288400603/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6514535851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1913796637/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1107951063/5000000000) := imul_nn (1913796637/10000000000) (1107951063/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-2103572279/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-898580643/5000000000) := imul_px (-2103572279/10000000000) (-898580643/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2591663867/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (92262531/250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (169976607/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2263148431/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp72 rp73 h1 h2
  have hx7r : (1690995919528255351/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3395126732565811929/128000000000000000) := imul_nn (1690995919528255351/64000000000000000) (3395126732565811929/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1351585/1048576) (1459295/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2745/2048) (53855/1048576) (by norm_num) hx7
  have hc7r : (1781260937/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (348039699/1250000000) := cos_encl2 _ (2745/2048) (isub (1781260937/10000000000) (348039699/1250000000) (imul_nn (2281282849/10000000000) (892303/3906250) pt71.1 hd7.1 (by norm_num)) (imul_px (-62502739/1250000000) (62502739/1250000000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9605442091/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1231615767/1250000000) := sin_encl2 _ (2745/2048) (iadd (9605442091/10000000000) (1231615767/1250000000) (imul_nn (1944552763/2000000000) (2433901103/2500000000) pt71.2 hd7.1 (by norm_num)) (imul_px (-29330431/2500000000) (29330431/2500000000) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1781260937/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (348039699/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9605442091/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1231615767/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (439858553/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (182664491/2500000000) := imul_nn (439858553/10000000000) (182664491/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (592983849/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2585595467/10000000000) := imul_nn (592983849/2500000000) (2585595467/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (151576121/500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1105289801/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3221818431/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2424371949/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp75 rp76 h1 h2
  have hx8r : (1807034699718964969/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14512422519389793733/512000000000000000) := imul_nn (1807034699718964969/64000000000000000) (14512422519389793733/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (25413/8192) (26315/8192) hx8r (by norm_num)
  have hd8 := dtrig _ (3233/1024) (451/8192) (by norm_num) hx8
  have hc8r : (-10007384627/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-311719329/312500000) := cos_encl2 _ (3233/1024) (isub (-10007384627/10000000000) (-311719329/312500000) (imul_py (-999877793/1000000000) (-399345009/400000000) pt74.1 hd8.1 (by norm_num)) (imul_nx (-8606697/10000000000) (8606697/10000000000) pt74.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-706802551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (197187013/5000000000) := sin_encl2 _ (3233/1024) (iadd (-706802551/10000000000) (197187013/5000000000) (imul_py (-156332721/10000000000) (-39023951/2500000000) pt74.2 hd8.1 (by norm_num)) (imul_nx (-55046983/1000000000) (55046983/1000000000) pt74.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10007384627/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-311719329/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-706802551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (197187013/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-598944429/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2237780413/10000000000) := imul_px (-598944429/2500000000) (-2237780413/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-84604613/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (9441353/1000000000) := imul_px (-84604613/5000000000) (9441353/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (9933511/156250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2183378791/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (610521841/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1235789357/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp78 rp79 h1 h2
  have hx9r : (477347039426090449/16000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15334430325235697669/512000000000000000) := imul_nn (477347039426090449/16000000000000000) (15334430325235697669/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2464799/524288) (2525665/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (9747/2048) (30433/524288) (by norm_num) hx9
  have hc9r : (-111903237/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (262134323/2500000000) := cos_encl2 _ (9747/2048) (isub (-111903237/10000000000) (262134323/2500000000) (imul_nn (46792221/1000000000) (93742369/2000000000) pt77.1 hd9.1 (by norm_num)) (imul_nx (-579825447/10000000000) (579825447/10000000000) pt77.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-10016216429/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9944974039/10000000000) := sin_encl2 _ (9747/2048) (iadd (-10016216429/10000000000) (-9944974039/10000000000) (imul_py (-9989009421/10000000000) (-9972181047/10000000000) pt77.2 hd9.1 (by norm_num)) (imul_px (-850219/312500000) (850219/312500000) pt77.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (-111903237/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (262134323/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-10016216429/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-9944974039/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (-6176483/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (46299091/2000000000) := imul_px (-6176483/2500000000) (46299091/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-552843611/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-204994177/1000000000) := imul_px (-552843611/2500000000) (-204994177/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (152759693/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1207437123/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (841234761/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1446607829/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-377324101/5000000000) (-85927327/5000000000) hM hS9 (by norm_num)
  have e2 := imul_nn (11422390739/10000000000) (1232406743/312500000) hT hI9 (by norm_num)
  have e3 := icmul (-55588347/2500000000) (416691819/2000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (10445389149/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (41348620217/10000000000) := iadd (10445389149/10000000000) (41348620217/10000000000) (iadd (10667742537/10000000000) (19632580561/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (4148380413/5000000000) (4114601407/1250000000) hT hS9 (by norm_num)
  have f2 := imul_py (-452064947/5000000000) (-59149319/2500000000) hM hI9 (by norm_num)
  have f3 := icmul (-4975592499/2500000000) (-1844947593/1000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (1686427127/625000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (26861655573/5000000000) := isub (1686427127/625000000) (26861655573/5000000000) (isub (4266679051/5000000000) (676418823/200000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-7234233/1000000000) (1930151/2500000000) hM hr9 (by norm_num)
  have u2 := imul_px (-3767866759/1250000000) (-5566873119/2000000000) hT hi9 (by norm_num)
  have hY := iadd (-15107638201/5000000000) (-27826644991/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-67352617/2000000000) (1577740997/5000000000) hT hr9 (by norm_num)
  have v2 := imul_nx (288273061/5000000000) (345527257/5000000000) hM hi9 (by norm_num)
  have hYI := isub (-1027817599/10000000000) (40295873/156250000) v1 v2 (by norm_num)
  have hm := imul_py (-115/512) (-99/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1860249366761/10000000000) (-922794189453/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2607/512) (29817504883/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-21531963679/5000000000) (1148979859/2500000000) hw hr9 (by norm_num)
  have g2 := imul_px (-13187533657/10000000000) (-5218943549/5000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-11250292203/2000000000) (-2920983831/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2946677/200000000) (345130843/2500000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (189167435407/5000000000) (411370790913/10000000000) hw hi9 (by norm_num)
  have hZI := isub (-411518124763/10000000000) (-188477173721/5000000000) g3 g4 (by norm_num)
  have hPR2 : (11918932391/5000000000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (451217329/80000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (683844159/312500000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (10149380383/2000000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (11918932391/5000000000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (683844159/312500000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (11/16) (23/32) (6979/512) (14469/65536) (11918932391/5000000000) (683844159/312500000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (869/64) ≤ t) (h4 : t ≤ (6979/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (869/64) ≤ t ∧ t ≤ (6979/512) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp80 rp81 h1 h2
  have hx2r : (301172449952891583/32000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2418737086567030243/256000000000000000) := imul_nn (301172449952891583/32000000000000000) (2418737086567030243/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (820105/262144) (829815/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6445/2048) (4855/262144) (by norm_num) hx2
  have hc2r : (-1000085167/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4998571947/5000000000) := cos_encl2 _ (6445/2048) (isub (-1000085167/1000000000) (-4998571947/5000000000) (imul_py (-9999855279/10000000000) (-1999628057/2000000000) pt56.1 hd2.1 (by norm_num)) (imul_nx (-996391/10000000000) (996391/10000000000) pt56.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-746877/31250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (32852583/2500000000) := sin_encl2 _ (6445/2048) (iadd (-746877/31250000) (32852583/2500000000) (imul_py (-6724971/1250000000) (-2689527/500000000) pt56.2 hd2.1 (by norm_num)) (imul_nx (-23150109/1250000000) (23150109/1250000000) pt56.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1000085167/1000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4998571947/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-746877/31250000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (32852583/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6076755651/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2972167971/5000000000) := imul_px (-6076755651/10000000000) (-2972167971/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-145222481/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (4990503/625000000) := imul_px (-145222481/10000000000) (4990503/625000000) hp2 hs2 (by norm_num)
  have hS2 : (3923244349/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2027832029/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-145222481/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (4990503/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp82 rp83 h1 h2
  have hx3r : (477347039425888841/32000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7667215162620944021/512000000000000000) := imul_nn (477347039425888841/32000000000000000) (7667215162620944021/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2464911/1048576) (2526065/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2437/1024) (30577/1048576) (by norm_num) hx3
  have hc3r : (-74378241/100000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7032239257/10000000000) := cos_encl2 _ (2437/1024) (isub (-74378241/100000000) (-7032239257/10000000000) (imul_py (-904571257/1250000000) (-7233493301/10000000000) pt59.1 hd3.1 (by norm_num)) (imul_px (-50313511/2500000000) (50313511/2500000000) pt59.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (417977599/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (3556309959/5000000000) := sin_encl2 _ (2437/1024) (iadd (417977599/625000000) (3556309959/5000000000) (imul_nn (6898663583/10000000000) (6901597919/10000000000) pt59.2 hd3.1 (by norm_num)) (imul_nx (-211021999/10000000000) (211021999/10000000000) pt59.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-74378241/100000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7032239257/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (417977599/625000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (3556309959/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-422109537/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-308498147/1000000000) := imul_px (-422109537/1250000000) (-308498147/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (2933809503/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3229229043/10000000000) := imul_nn (2933809503/10000000000) (3229229043/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (546368053/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (242670647/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1394293511/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (3309077091/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp84 rp85 h1 h2
  have hx4r : (602344899906187251/32000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (483747417313096181/25600000000000000) := imul_nn (602344899906187251/32000000000000000) (483747417313096181/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 2 (6560833/1048576) (6637503/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (12889/2048) (38335/1048576) (by norm_num) hx4
  have hc4r : (9989034789/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (10003227649/10000000000) := cos_encl2 _ (12889/2048) (isub (9989034789/10000000000) (10003227649/10000000000) (imul_nn (4996394987/5000000000) (624967029/625000000) pt62.1 hd4.1 (by norm_num)) (imul_px (-751037/2000000000) (751037/2000000000) pt62.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (-262924973/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (234143599/5000000000) := sin_encl2 _ (12889/2048) (iadd (-262924973/10000000000) (234143599/5000000000) (imul_nn (10264679/1000000000) (20543087/2000000000) pt62.2 hd4.1 (by norm_num)) (imul_px (-365571763/10000000000) (365571763/10000000000) pt62.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9989034789/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (10003227649/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (-262924973/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (234143599/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3531655569/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3693258339/10000000000) := imul_nn (3531655569/10000000000) (3693258339/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (-97073653/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (43223689/2500000000) := imul_px (-97073653/10000000000) (43223689/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2039011811/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4663940927/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2691513369/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3481971847/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp86 rp87 h1 h2
  have hx5r : (1398601545904422123/64000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1123226719088379521/51200000000000000) := imul_nn (1398601545904422123/64000000000000000) (1123226719088379521/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (98413/32768) (101203/32768) hx5r (by norm_num)
  have hd5 := dtrig _ (3119/1024) (1395/32768) (by norm_num) hx5
  have hc5r : (-999492483/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396182031/400000000) := cos_encl2 _ (3119/1024) (isub (-999492483/1000000000) (-396182031/400000000) (imul_py (-622140501/625000000) (-9945227589/10000000000) pt65.1 hd5.1 (by norm_num)) (imul_px (-20338407/5000000000) (20338407/5000000000) pt65.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (265422003/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1379254777/10000000000) := sin_encl2 _ (3119/1024) (iadd (265422003/5000000000) (1379254777/10000000000) (imul_nn (954616467/10000000000) (238870579/2500000000) pt65.2 hd5.1 (by norm_num)) (imul_nx (-423772461/10000000000) (423772461/10000000000) pt65.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-999492483/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-396182031/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (265422003/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (1379254777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1571683333/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1481074937/5000000000) := imul_px (-1571683333/5000000000) (-1481074937/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (31751859/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (86754099/2000000000) := imul_nn (31751859/2000000000) (86754099/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (233664239/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1701791053/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (356284083/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1957871171/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (1557038978758368149/64000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2500937867149761431/102400000000000000) := imul_nn (1557038978758368149/64000000000000000) (2500937867149761431/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (89769/16384) (91319/16384) hx6r (by norm_num)
  have hd6 := dtrig _ (5659/1024) (775/16384) (by norm_num) hx6
  have hc6r : (6937327719/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (7595026753/10000000000) := cos_encl2 _ (5659/1024) (isub (6937327719/10000000000) (7595026753/10000000000) (imul_nn (3631055219/5000000000) (3635122017/5000000000) pt68.1 hd6.1 (by norm_num)) (imul_nx (-324782719/10000000000) (324782719/10000000000) pt68.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-288400603/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6514535851/10000000000) := sin_encl2 _ (5659/1024) (iadd (-288400603/400000000) (-6514535851/10000000000) (imul_py (-3433058101/5000000000) (-1714608681/2500000000) pt68.2 hd6.1 (by norm_num)) (imul_px (-343898873/10000000000) (343898873/10000000000) pt68.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (6937327719/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (7595026753/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-288400603/400000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-6514535851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1809582999/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1047618979/5000000000) := imul_nn (1809582999/10000000000) (1047618979/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-497256223/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-339859779/2000000000) := imul_px (-497256223/2500000000) (-339859779/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (548847991/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3797029011/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (215311943/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2216443447/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp90 rp91 h1 h2
  have hx7r : (1690995919528255351/64000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3395126732565811929/128000000000000000) := imul_nn (1690995919528255351/64000000000000000) (3395126732565811929/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1351585/1048576) (1459295/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (2745/2048) (53855/1048576) (by norm_num) hx7
  have hc7r : (1781260937/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (348039699/1250000000) := cos_encl2 _ (2745/2048) (isub (1781260937/10000000000) (348039699/1250000000) (imul_nn (2281282849/10000000000) (892303/3906250) pt71.1 hd7.1 (by norm_num)) (imul_px (-62502739/1250000000) (62502739/1250000000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9605442091/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1231615767/1250000000) := sin_encl2 _ (2745/2048) (iadd (9605442091/10000000000) (1231615767/1250000000) (imul_nn (1944552763/2000000000) (2433901103/2500000000) pt71.2 hd7.1 (by norm_num)) (imul_px (-29330431/2500000000) (29330431/2500000000) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (1781260937/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (348039699/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9605442091/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1231615767/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (413907921/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (687550803/10000000000) := imul_nn (413907921/10000000000) (687550803/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1115998361/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2433051207/10000000000) := imul_nn (1115998361/5000000000) (2433051207/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (789536969/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2242289907/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1546622247/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2324747327/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp92 rp93 h1 h2
  have hx8r : (1807034699718964969/64000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14512422519389793733/512000000000000000) := imul_nn (1807034699718964969/64000000000000000) (14512422519389793733/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (25413/8192) (26315/8192) hx8r (by norm_num)
  have hd8 := dtrig _ (3233/1024) (451/8192) (by norm_num) hx8
  have hc8r : (-10007384627/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-311719329/312500000) := cos_encl2 _ (3233/1024) (isub (-10007384627/10000000000) (-311719329/312500000) (imul_py (-999877793/1000000000) (-399345009/400000000) pt74.1 hd8.1 (by norm_num)) (imul_nx (-8606697/10000000000) (8606697/10000000000) pt74.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-706802551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (197187013/5000000000) := sin_encl2 _ (3233/1024) (iadd (-706802551/10000000000) (197187013/5000000000) (imul_py (-156332721/10000000000) (-39023951/2500000000) pt74.2 hd8.1 (by norm_num)) (imul_nx (-55046983/1000000000) (55046983/1000000000) pt74.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-10007384627/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-311719329/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-706802551/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (197187013/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1122522179/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2096988023/10000000000) := imul_px (-1122522179/5000000000) (-2096988023/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-31712643/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (11059173/1250000000) := imul_px (-31712643/2000000000) (11059173/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (456551759/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (2387591791/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2934681279/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2368984019/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have e1 := imul_py (-41969387/625000000) (-228275879/10000000000) hM hS8 (by norm_num)
  have e2 := imul_nn (39847469241/10000000000) (1291651521/200000000) hT hI8 (by norm_num)
  have e3 := icmul (-1122522179/625000000) (-2096988023/1250000000) (((8:ℕ)):ℝ) (by positivity) hr8 (by norm_num)
  have hPR : (4243120837/2000000000) ≤ PRe 8 σ t ∧ PRe 8 σ t ≤ (47578395987/10000000000) := iadd (4243120837/2000000000) (47578395987/10000000000) (iadd (39175959049/10000000000) (64354300171/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2479646741/2000000000) (32544927949/10000000000) hT hS8 (by norm_num)
  have f2 := imul_py (-1332553511/10000000000) (-733670319/10000000000) hM hI8 (by norm_num)
  have f3 := icmul (-31712643/250000000) (11059173/156250000) (((8:ℕ)):ℝ) (by positivity) hi8 (by norm_num)
  have hPI : (1553014619/1250000000) ≤ PIm 8 σ t ∧ PIm 8 σ t ≤ (1757299359/500000000) := isub (1553014619/1250000000) (1757299359/500000000) (isub (1641488003/1250000000) (1693874073/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (104849401/2000000000) (315709363/5000000000) hM hr8 (by norm_num)
  have u2 := imul_px (-1080676443/5000000000) (9421627/78125000) hT hi8 (by norm_num)
  have hY := iadd (-1637105881/10000000000) (918693491/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6120376787/2000000000) (-28473165499/10000000000) hT hr8 (by norm_num)
  have v2 := imul_nx (-1244157/500000000) (8919181/2000000000) hM hi8 (by norm_num)
  have hYI := isub (-191540499/62500000) (-28448282359/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1860112648011/10000000000) (-461362915039/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (6083/1024) (6979/1024) hT h2s (by norm_num)
  have g1 := imul_nx (386989002837/10000000000) (417603540567/10000000000) hw hr8 (by norm_num)
  have g2 := imul_px (-1080676443/10000000000) (9421627/156250000) hwi hi8 (by norm_num)
  have hZ := iadd (192954163197/5000000000) (83641304939/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-956308873/625000000) (-6228504953/5000000000) hwi hr8 (by norm_num)
  have g4 := imul_nx (-822852303/500000000) (14747272087/5000000000) hw hi8 (by norm_num)
  have hZI := isub (-22397743071/5000000000) (2000018077/5000000000) g3 g4 (by norm_num)
  have hPR2 : (24316789093/10000000000) ≤ PRe2 8 σ t ∧ PRe2 8 σ t ≤ (26376633447/5000000000) := PRe2_encl 8 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (26181638483/10000000000) ≤ PIm2 8 σ t ∧ PIm2 8 σ t ≤ (789232721/156250000) := PIm2_encl 8 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (24316789093/10000000000)^2 ≤ PRe2 8 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (26181638483/10000000000)^2 ≤ PIm2 8 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 8 σ t (23/32) (3/4) (6979/512) (940945/4194304) (24316789093/10000000000) (26181638483/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp8.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (6979/512) ≤ t) (h4 : t ≤ (3503/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6979/512) ≤ t ∧ t ≤ (3503/256) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2r : (2418737086560679353/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1214047286752300751/128000000000000000) := imul_nn (2418737086560679353/256000000000000000) (1214047286752300751/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (414797/131072) (419635/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6519/2048) (2419/131072) (by norm_num) hx2
  have hc2r : (-9999043869/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4991011953/5000000000) := cos_encl2 _ (6519/2048) (isub (-9999043869/10000000000) (-4991011953/5000000000) (imul_py (-9991384669/10000000000) (-4994841553/5000000000) pt94.1 hd2.1 (by norm_num)) (imul_nx (-4787/6250000) (4787/6250000) pt94.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-74925623/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-230542197/10000000000) := sin_encl2 _ (6519/2048) (iadd (-74925623/1250000000) (-230542197/10000000000) (imul_py (-41500893/1000000000) (-414938251/10000000000) pt94.2 hd2.1 (by norm_num)) (imul_nx (-92198027/5000000000) (92198027/5000000000) pt94.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9999043869/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4991011953/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-74925623/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-230542197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1241739387/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6065312477/10000000000) := imul_px (-1241739387/2000000000) (-6065312477/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-14887519/400000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-7004143/500000000) := imul_px (-14887519/400000000) (-7004143/500000000) hp2 hs2 (by norm_num)
  have hS2 : (758260613/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3934687523/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-14887519/400000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-7004143/500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp60 rp61 h1 h2
  have hx3r : (3833607581304117631/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3848438847207503497/256000000000000000) := imul_nn (3833607581304117631/256000000000000000) (3848438847207503497/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1262697/524288) (1293207/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (39/16) (15255/524288) (by norm_num) hx3
  have hc3r : (-7810346979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7430411171/10000000000) := cos_encl2 _ (39/16) (isub (-7810346979/10000000000) (-7430411171/10000000000) (imul_py (-3810996147/5000000000) (-238086433/312500000) pt95.1 hd3.1 (by norm_num)) (imul_px (-37670937/2000000000) (37670937/2000000000) pt95.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1249782169/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6695199261/10000000000) := sin_encl2 _ (39/16) (iadd (1249782169/2000000000) (6695199261/10000000000) (imul_nn (1617671233/2500000000) (3236712587/5000000000) pt95.2 hd3.1 (by norm_num)) (imul_nx (-221774087/10000000000) (221774087/10000000000) pt95.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7810346979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7430411171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1249782169/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6695199261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-917465253/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3373508507/10000000000) := imul_px (-917465253/2500000000) (-3373508507/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1418545583/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1572942329/5000000000) := imul_nn (1418545583/5000000000) (1572942329/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (121442053/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (70147377/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2464903191/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1502900899/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp63 rp64 h1 h2
  have hx4r : (4837474173124603941/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (242809457350304617/12800000000000000) := imul_nn (4837474173124603941/256000000000000000) (242809457350304617/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (12275/262144) (31501/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (171/2048) (9613/262144) (by norm_num) hx4
  have hc4r : (124098487/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1999149057/2000000000) := cos_encl2 _ (171/2048) (isub (124098487/125000000) (1999149057/2000000000) (imul_nn (4979230993/5000000000) (9965162259/10000000000) pt96.1 hd4.1 (by norm_num)) (imul_px (-15291513/5000000000) (15291513/5000000000) pt96.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (468001031/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1199420433/10000000000) := sin_encl2 _ (171/2048) (iadd (468001031/10000000000) (1199420433/10000000000) (imul_nn (208357589/2500000000) (208497777/2500000000) pt96.2 hd4.1 (by norm_num)) (imul_px (-14617173/400000000) (14617173/400000000) pt96.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (124098487/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1999149057/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (468001031/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1199420433/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3665436141/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1926944207/5000000000) := imul_nn (3665436141/10000000000) (1926944207/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (172788961/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (462440007/10000000000) := imul_nn (172788961/10000000000) (462440007/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1893439097/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (441506743/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (329711519/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (693648361/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp66 rp67 h1 h2
  have hx5r : (11232267190871072493/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (563786100725976997/25600000000000000) := imul_nn (11232267190871072493/512000000000000000) (563786100725976997/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3238397/1048576) (3327491/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1603/512) (44547/1048576) (by norm_num) hx5
  have hc5r : (-10003983757/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399433623/400000000) := cos_encl2 _ (1603/512) (isub (-10003983757/10000000000) (-399433623/400000000) (imul_py (-999942399/1000000000) (-4995200171/5000000000) pt97.1 hd5.1 (by norm_num)) (imul_px (-4559767/10000000000) (4559767/10000000000) pt97.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3969687/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (532139553/10000000000) := sin_encl2 _ (1603/512) (iadd (-3969687/125000000) (532139553/10000000000) (imul_nn (107233867/10000000000) (53665363/5000000000) pt97.2 hd5.1 (by norm_num)) (imul_nx (-424808827/10000000000) (424808827/10000000000) pt97.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-10003983757/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-399433623/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3969687/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (532139553/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3308501483/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-125620269/400000000) := imul_px (-3308501483/10000000000) (-125620269/400000000) hp5 hc5 (by norm_num)
  have hi5 : (-105027883/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (175988341/10000000000) := imul_px (-105027883/10000000000) (175988341/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (478376711/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (254912141/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2532664269/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1822115073/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp69 rp70 h1 h2
  have hx6r : (12504689335736077459/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1255306684141798867/51200000000000000) := imul_nn (12504689335736077459/512000000000000000) (1255306684141798867/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5844409/1048576) (5943879/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1439/256) (49735/1048576) (by norm_num) hx6
  have hc6r : (948327387/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1635734367/2000000000) := cos_encl2 _ (1439/256) (isub (948327387/1250000000) (1635734367/2000000000) (imul_nn (315128383/400000000) (1971770339/2500000000) pt98.1 hd6.1 (by norm_num)) (imul_nx (-291590479/10000000000) (291590479/10000000000) pt98.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6521770331/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5766670929/10000000000) := sin_encl2 _ (1439/256) (iadd (-6521770331/10000000000) (-5766670929/10000000000) (imul_py (-6147678237/10000000000) (-6140763023/10000000000) pt98.2 hd6.1 (by norm_num)) (imul_px (-187046047/5000000000) (187046047/5000000000) pt98.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (948327387/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1635734367/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6521770331/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5766670929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1046458139/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2386184657/10000000000) := imul_nn (1046458139/5000000000) (2386184657/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-951386033/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1590848217/10000000000) := imul_px (-951386033/5000000000) (-1590848217/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2571292989/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1830372681/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (629892203/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (2053381929/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp72 rp73 h1 h2
  have hx7r : (13580506930250511041/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1704130813035970653/64000000000000000) := imul_nn (13580506930250511041/512000000000000000) (1704130813035970653/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (91189/65536) (97931/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (2955/2048) (3371/65536) (by norm_num) hx7
  have hc7r : (15278153/200000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1785936741/10000000000) := cos_encl2 _ (2955/2048) (isub (15278153/200000000) (1785936741/10000000000) (imul_nn (637039169/5000000000) (1275766053/10000000000) pt99.1 hd7.1 (by norm_num)) (imul_px (-7971417/156250000) (7971417/156250000) pt99.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1229943027/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983909261/10000000000) := sin_encl2 _ (2955/2048) (iadd (1229943027/1250000000) (9983909261/10000000000) (imul_nn (9905166277/10000000000) (12397859/12500000) pt99.2 hd7.1 (by norm_num)) (imul_px (-65622061/10000000000) (65622061/10000000000) pt99.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (15278153/200000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1785936741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1229943027/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9983909261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (47159193/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (234331907/5000000000) := imul_nn (47159193/2500000000) (234331907/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2429743783/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1309983967/5000000000) := imul_nn (2429743783/10000000000) (1309983967/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2759929761/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (516176147/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1529817993/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4673349863/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp75 rp76 h1 h2
  have hx8r : (14512422519377050079/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7284283720507586681/256000000000000000) := imul_nn (14512422519377050079/512000000000000000) (7284283720507586681/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3367717/1048576) (3482843/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3345/1024) (57563/1048576) (by norm_num) hx8
  have hc8r : (-4995206151/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-245964209/250000000) := cos_encl2 _ (3345/1024) (isub (-4995206151/5000000000) (-245964209/250000000) (imul_py (-1984393113/2000000000) (-9907015097/10000000000) pt100.1 hd8.1 (by norm_num)) (imul_nx (-68446737/10000000000) (68446737/10000000000) pt100.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1791515469/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-700277247/10000000000) := sin_encl2 _ (3345/1024) (iadd (-1791515469/10000000000) (-700277247/10000000000) (imul_py (-77927233/625000000) (-311239247/2500000000) pt100.2 hd8.1 (by norm_num)) (imul_nx (-544679741/10000000000) (544679741/10000000000) pt100.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4995206151/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-245964209/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1791515469/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-700277247/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-95668581/400000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2207169391/10000000000) := imul_px (-95668581/400000000) (-2207169391/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-85778113/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-157099127/10000000000) := imul_px (-85778113/2000000000) (-157099127/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (92053809/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (384447957/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2630745421/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (282265671/625000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp78 rp79 h1 h2
  have hx9r : (3833607581305736759/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7696877694411899833/256000000000000000) := imul_nn (3833607581305736759/128000000000000000) (7696877694411899833/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5051321/1048576) (5173319/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9985/2048) (60999/1048576) (by norm_num) hx9
  have hc9r : (261753123/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2197783009/10000000000) := cos_encl2 _ (9985/2048) (isub (261753123/2500000000) (2197783009/10000000000) (imul_nn (1621023991/10000000000) (162377151/1000000000) pt101.1 hd9.1 (by norm_num)) (imul_nx (-574011499/10000000000) (574011499/10000000000) pt101.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9961747629/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4878065843/5000000000) := sin_encl2 _ (9985/2048) (iadd (-9961747629/10000000000) (-4878065843/5000000000) (imul_py (-9867287677/10000000000) (-4925295819/5000000000) pt101.2 hd9.1 (by norm_num)) (imul_px (-5903747/625000000) (5903747/625000000) pt101.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (261753123/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2197783009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9961747629/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4878065843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (215819029/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (60653157/1250000000) := imul_nn (215819029/10000000000) (60653157/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-1099674427/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1005507997/5000000000) := imul_px (-1099674427/5000000000) (-1005507997/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (116806853/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2407465041/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (431396567/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1252617371/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp103 rp104 h1 h2
  have hx10r : (1606974136399891469/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4032977790380633907/128000000000000000) := imul_nn (1606974136399891469/51200000000000000) (4032977790380633907/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 4 (6556773/1048576) (6684571/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (12931/2048) (63899/1048576) (by norm_num) hx10
  have hc10r : (995795083/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2002803441/2000000000) := cos_encl2 _ (12931/2048) (isub (995795083/1000000000) (2002803441/2000000000) (imul_nn (124708807/125000000) (399810539/400000000) pt102.1 hd10.1 (by norm_num)) (imul_px (-1875373/1000000000) (1875373/1000000000) pt102.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (-150962181/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (916846483/10000000000) := sin_encl2 _ (12931/2048) (iadd (-150962181/5000000000) (916846483/10000000000) (imul_nn (38396919/1250000000) (307746769/10000000000) pt102.2 hd10.1 (by norm_num)) (imul_px (-304549857/5000000000) (304549857/5000000000) pt102.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (995795083/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2002803441/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (-150962181/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (916846483/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (95145817/500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2056405111/10000000000) := imul_nn (95145817/500000000) (2056405111/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (-62000973/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (47069217/2500000000) := imul_px (-62000973/10000000000) (47069217/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (497390121/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (557983769/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (184697797/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (269351161/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp106 rp107 h1 h2
  have hx11r : (8367455554426645943/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8399827140615818289/256000000000000000) := imul_nn (8367455554426645943/256000000000000000) (8399827140615818289/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1330783/1048576) (1463713/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (2729/2048) (66465/1048576) (by norm_num) hx11
  have hc11r : (434898099/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (148811763/500000000) := cos_encl2 _ (2729/2048) (isub (434898099/2500000000) (148811763/500000000) (imul_nn (2355543051/10000000000) (472056921/2000000000) pt105.1 hd11.1 (by norm_num)) (imul_px (-123190131/2000000000) (123190131/2000000000) pt105.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (5967707/6250000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4933535171/5000000000) := sin_encl2 _ (2729/2048) (iadd (5967707/6250000) (4933535171/5000000000) (imul_nn (4848970057/5000000000) (2429365357/2500000000) pt105.2 hd11.1 (by norm_num)) (imul_px (-74804457/5000000000) (74804457/5000000000) pt105.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (434898099/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (148811763/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (5967707/6250000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4933535171/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (310417489/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (572413837/10000000000) := imul_nn (310417489/10000000000) (572413837/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1703829589/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (379543087/2000000000) := imul_nn (1703829589/10000000000) (379543087/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1398684047/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (5036283989/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2073225183/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (918245409/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1573838747/10000000000) (-24586243/312500000) hM hS11 (by norm_num)
  have e2 := imul_nn (14129920461/5000000000) (31412242849/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (3414592379/10000000000) (6296552207/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (15050297277/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (68334278129/10000000000) := iadd (15050297277/5000000000) (68334278129/10000000000) (iadd (1067440087/400000000) (31018862961/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38130531109/10000000000) (17228616029/2500000000) hT hS11 (by norm_num)
  have f2 := imul_py (-358689613/2500000000) (-291547291/5000000000) hM hI11 (by norm_num)
  have f3 := icmul (18742125479/10000000000) (4174973957/2000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (8919377953/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (51607097089/10000000000) := isub (8919377953/5000000000) (51607097089/10000000000) (isub (38713625691/10000000000) (8793652821/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-7155173/400000000) (-43652459/5000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (11612330763/5000000000) (12983783533/5000000000) hT hi11 (by norm_num)
  have hY := iadd (23045782201/10000000000) (6470065537/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (211562857/500000000) (7832678403/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-296518037/5000000000) (-479202071/10000000000) hM hi11 (by norm_num)
  have hYI := isub (4710459211/10000000000) (8425714477/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-115/512) (-99/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1874653472901/10000000000) (-46498421669/250000000) hm hsq (by norm_num)
  have hwi := imul_nn (1597366333/312500000) (59865722657/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-107307758747/10000000000) (-57735693187/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (1088656009/1250000000) (355025331/312500000) hwi hi11 (by norm_num)
  have hZ := iadd (-3943940427/400000000) (-9274976519/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1586721427/10000000000) (1713398401/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-355755883081/10000000000) (-12676061869/400000000) hw hi11 (by norm_num)
  have hZI := isub (39811033519/1250000000) (359182679883/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3282701013/2000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (56460062161/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16038688577/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (51972948393/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3282701013/2000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (16038688577/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (11/16) (23/32) (3503/256) (3226731/16777216) (3282701013/2000000000) (16038688577/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (6979/512) ≤ t) (h4 : t ≤ (3503/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (6979/512) ≤ t ∧ t ≤ (3503/256) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp80 rp81 h1 h2
  have hx2r : (2418737086560679353/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1214047286752300751/128000000000000000) := imul_nn (2418737086560679353/256000000000000000) (1214047286752300751/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (414797/131072) (419635/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (6519/2048) (2419/131072) (by norm_num) hx2
  have hc2r : (-9999043869/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4991011953/5000000000) := cos_encl2 _ (6519/2048) (isub (-9999043869/10000000000) (-4991011953/5000000000) (imul_py (-9991384669/10000000000) (-4994841553/5000000000) pt94.1 hd2.1 (by norm_num)) (imul_nx (-4787/6250000) (4787/6250000) pt94.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-74925623/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-230542197/10000000000) := sin_encl2 _ (6519/2048) (iadd (-74925623/1250000000) (-230542197/10000000000) (imul_py (-41500893/1000000000) (-414938251/10000000000) pt94.2 hd2.1 (by norm_num)) (imul_nx (-92198027/5000000000) (92198027/5000000000) pt94.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9999043869/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4991011953/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-74925623/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-230542197/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1518914297/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2967672773/5000000000) := imul_px (-1518914297/2500000000) (-2967672773/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-45526593/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-68540589/5000000000) := imul_px (-45526593/1250000000) (-68540589/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (981085703/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2032327227/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-45526593/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-68540589/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp82 rp83 h1 h2
  have hx3r : (3833607581304117631/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3848438847207503497/256000000000000000) := imul_nn (3833607581304117631/256000000000000000) (3848438847207503497/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1262697/524288) (1293207/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (39/16) (15255/524288) (by norm_num) hx3
  have hc3r : (-7810346979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7430411171/10000000000) := cos_encl2 _ (39/16) (isub (-7810346979/10000000000) (-7430411171/10000000000) (imul_py (-3810996147/5000000000) (-238086433/312500000) pt95.1 hd3.1 (by norm_num)) (imul_px (-37670937/2000000000) (37670937/2000000000) pt95.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1249782169/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6695199261/10000000000) := sin_encl2 _ (39/16) (iadd (1249782169/2000000000) (6695199261/10000000000) (imul_nn (1617671233/2500000000) (3236712587/5000000000) pt95.2 hd3.1 (by norm_num)) (imul_nx (-221774087/10000000000) (221774087/10000000000) pt95.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-7810346979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-7430411171/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1249782169/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6695199261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3546006899/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-203728499/625000000) := imul_px (-3546006899/10000000000) (-203728499/625000000) hp3 hc3 (by norm_num)
  have hi3 : (2741342189/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (151985711/500000000) := imul_nn (2741342189/10000000000) (151985711/500000000) hp3 hs3 (by norm_num)
  have hS3 : (378335913/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (80499847/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (475425889/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1451316521/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp84 rp85 h1 h2
  have hx4r : (4837474173124603941/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (242809457350304617/12800000000000000) := imul_nn (4837474173124603941/256000000000000000) (242809457350304617/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (12275/262144) (31501/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (171/2048) (9613/262144) (by norm_num) hx4
  have hc4r : (124098487/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1999149057/2000000000) := cos_encl2 _ (171/2048) (isub (124098487/125000000) (1999149057/2000000000) (imul_nn (4979230993/5000000000) (9965162259/10000000000) pt96.1 hd4.1 (by norm_num)) (imul_px (-15291513/5000000000) (15291513/5000000000) pt96.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (468001031/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1199420433/10000000000) := sin_encl2 _ (171/2048) (iadd (468001031/10000000000) (1199420433/10000000000) (imul_nn (208357589/2500000000) (208497777/2500000000) pt96.2 hd4.1 (by norm_num)) (imul_px (-14617173/400000000) (14617173/400000000) pt96.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (124098487/125000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1999149057/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (468001031/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1199420433/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (54844277/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3690495801/10000000000) := imul_nn (54844277/156250000) (3690495801/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (82731639/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (442834021/10000000000) := imul_nn (82731639/5000000000) (442834021/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3888369641/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4495494271/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2542592723/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3345467063/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp86 rp87 h1 h2
  have hx5r : (11232267190871072493/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (563786100725976997/25600000000000000) := imul_nn (11232267190871072493/512000000000000000) (563786100725976997/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3238397/1048576) (3327491/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1603/512) (44547/1048576) (by norm_num) hx5
  have hc5r : (-10003983757/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399433623/400000000) := cos_encl2 _ (1603/512) (isub (-10003983757/10000000000) (-399433623/400000000) (imul_py (-999942399/1000000000) (-4995200171/5000000000) pt97.1 hd5.1 (by norm_num)) (imul_px (-4559767/10000000000) (4559767/10000000000) pt97.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3969687/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (532139553/10000000000) := sin_encl2 _ (1603/512) (iadd (-3969687/125000000) (532139553/10000000000) (imul_nn (107233867/10000000000) (53665363/5000000000) pt97.2 hd5.1 (by norm_num)) (imul_nx (-424808827/10000000000) (424808827/10000000000) pt97.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-10003983757/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-399433623/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3969687/125000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (532139553/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-629243133/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-149323059/500000000) := imul_px (-629243133/2000000000) (-149323059/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-6242259/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (16735591/1000000000) := imul_px (-6242259/625000000) (16735591/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (92769247/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1509033091/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2442716579/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3512822973/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (12504689335736077459/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1255306684141798867/51200000000000000) := imul_nn (12504689335736077459/512000000000000000) (1255306684141798867/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5844409/1048576) (5943879/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (1439/256) (49735/1048576) (by norm_num) hx6
  have hc6r : (948327387/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1635734367/2000000000) := cos_encl2 _ (1439/256) (isub (948327387/1250000000) (1635734367/2000000000) (imul_nn (315128383/400000000) (1971770339/2500000000) pt98.1 hd6.1 (by norm_num)) (imul_nx (-291590479/10000000000) (291590479/10000000000) pt98.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-6521770331/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5766670929/10000000000) := sin_encl2 _ (1439/256) (iadd (-6521770331/10000000000) (-5766670929/10000000000) (imul_py (-6147678237/10000000000) (-6140763023/10000000000) pt98.2 hd6.1 (by norm_num)) (imul_px (-187046047/5000000000) (187046047/5000000000) pt98.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (948327387/1250000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1635734367/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-6521770331/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-5766670929/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1978948883/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (70507749/312500000) := imul_nn (1978948883/10000000000) (70507749/312500000) hp6 hc6 (by norm_num)
  have hi6 : (-899579501/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1504220371/10000000000) := imul_px (-899579501/5000000000) (-1504220371/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2721102859/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3765281059/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (643557577/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1004301301/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp90 rp91 h1 h2
  have hx7r : (13580506930250511041/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1704130813035970653/64000000000000000) := imul_nn (13580506930250511041/512000000000000000) (1704130813035970653/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (91189/65536) (97931/65536) hx7r (by norm_num)
  have hd7 := dtrig _ (2955/2048) (3371/65536) (by norm_num) hx7
  have hc7r : (15278153/200000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1785936741/10000000000) := cos_encl2 _ (2955/2048) (isub (15278153/200000000) (1785936741/10000000000) (imul_nn (637039169/5000000000) (1275766053/10000000000) pt99.1 hd7.1 (by norm_num)) (imul_px (-7971417/156250000) (7971417/156250000) pt99.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (1229943027/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983909261/10000000000) := sin_encl2 _ (2955/2048) (iadd (1229943027/1250000000) (9983909261/10000000000) (imul_nn (9905166277/10000000000) (12397859/12500000) pt99.2 hd7.1 (by norm_num)) (imul_px (-65622061/10000000000) (65622061/10000000000) pt99.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (15278153/200000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (1785936741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (1229943027/1250000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9983909261/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (177507641/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (220506857/5000000000) := imul_nn (177507641/10000000000) (220506857/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2286394549/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (38521809/156250000) := imul_nn (2286394549/10000000000) (38521809/156250000) hp7 hs7 (by norm_num)
  have hS7 : (5797221/20000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (4206294773/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1464976063/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2236999189/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp92 rp93 h1 h2
  have hx8r : (14512422519377050079/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7284283720507586681/256000000000000000) := imul_nn (14512422519377050079/512000000000000000) (7284283720507586681/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3367717/1048576) (3482843/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3345/1024) (57563/1048576) (by norm_num) hx8
  have hc8r : (-4995206151/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-245964209/250000000) := cos_encl2 _ (3345/1024) (isub (-4995206151/5000000000) (-245964209/250000000) (imul_py (-1984393113/2000000000) (-9907015097/10000000000) pt100.1 hd8.1 (by norm_num)) (imul_nx (-68446737/10000000000) (68446737/10000000000) pt100.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1791515469/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-700277247/10000000000) := sin_encl2 _ (3345/1024) (iadd (-1791515469/10000000000) (-700277247/10000000000) (imul_py (-77927233/625000000) (-311239247/2500000000) pt100.2 hd8.1 (by norm_num)) (imul_nx (-544679741/10000000000) (544679741/10000000000) pt100.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4995206151/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-245964209/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1791515469/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-700277247/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2241236807/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2068302927/10000000000) := imul_px (-2241236807/10000000000) (-2068302927/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-401906377/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-18401883/1250000000) := imul_px (-401906377/10000000000) (-18401883/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (657373693/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1068995923/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2528045749/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2163391657/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp108 rp109 h1 h2
  have hx9r : (3833607581305736759/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7696877694411899833/256000000000000000) := imul_nn (3833607581305736759/128000000000000000) (7696877694411899833/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5051321/1048576) (5173319/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (9985/2048) (60999/1048576) (by norm_num) hx9
  have hc9r : (261753123/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2197783009/10000000000) := cos_encl2 _ (9985/2048) (isub (261753123/2500000000) (2197783009/10000000000) (imul_nn (1621023991/10000000000) (162377151/1000000000) pt101.1 hd9.1 (by norm_num)) (imul_nx (-574011499/10000000000) (574011499/10000000000) pt101.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9961747629/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4878065843/5000000000) := sin_encl2 _ (9985/2048) (iadd (-9961747629/10000000000) (-4878065843/5000000000) (imul_py (-9867287677/10000000000) (-4925295819/5000000000) pt101.2 hd9.1 (by norm_num)) (imul_px (-5903747/625000000) (5903747/625000000) pt101.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (261753123/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (2197783009/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9961747629/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4878065843/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (201497477/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (453026191/10000000000) := imul_nn (201497477/10000000000) (453026191/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2053402253/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1877566833/10000000000) := imul_px (-2053402253/10000000000) (-1877566833/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (85887117/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2591018037/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (59330437/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2449216481/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have e1 := imul_py (-728723823/10000000000) (-6709931/312500000) hM hS9 (by norm_num)
  have e2 := imul_nn (6469798747/10000000000) (8378520833/2500000000) hT hI9 (by norm_num)
  have e3 := icmul (1813477293/10000000000) (4077235719/10000000000) (((9:ℕ)):ℝ) (by positivity) hr9 (by norm_num)
  have hPR : (7554552217/10000000000) ≤ PRe 9 σ t ∧ PRe 9 σ t ≤ (37376601259/10000000000) := iadd (7554552217/10000000000) (37376601259/10000000000) (iadd (1435268731/2500000000) (1664968277/500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (11707152139/10000000000) (17727219109/5000000000) hT hS9 (by norm_num)
  have f2 := imul_py (-86105267/1250000000) (-59330437/5000000000) hM hI9 (by norm_num)
  have f3 := icmul (-18480620277/10000000000) (-16898101497/10000000000) (((9:ℕ)):ℝ) (by positivity) hi9 (by norm_num)
  have hPI : (2872391451/1000000000) ≤ PIm 9 σ t ∧ PIm 9 σ t ≤ (54623900631/10000000000) := isub (2872391451/1000000000) (54623900631/10000000000) (isub (11825813013/10000000000) (18071640177/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-127413617/10000000000) (-50374369/10000000000) hM hr9 (by norm_num)
  have u2 := imul_px (-7024480559/2500000000) (-25592849467/10000000000) hT hi9 (by norm_num)
  have hY := iadd (-28225335853/10000000000) (-6410805959/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2746583773/10000000000) (1549756589/2500000000) hT hr9 (by norm_num)
  have v2 := imul_nx (117347927/2500000000) (72189923/1250000000) hM hi9 (by norm_num)
  have hYI := isub (2169064389/10000000000) (716204331/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1874516754151/10000000000) (-185980014801/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (11927001953/2000000000) (3503/512) hT h2s (by norm_num)
  have g1 := imul_py (-8492051851/1000000000) (-18737251877/5000000000) hw hr9 (by norm_num)
  have g2 := imul_px (-7024480559/5000000000) (-5598435821/5000000000) hwi hi9 (by norm_num)
  have hZ := iadd (-24742369907/2500000000) (-12167843849/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (751019/6250000) (1549756589/5000000000) hwi hr9 (by norm_num)
  have g4 := imul_nx (349189907391/10000000000) (192456846313/5000000000) hw hi9 (by norm_num)
  have hZI := isub (-191856031113/5000000000) (-346090394213/10000000000) g3 g4 (by norm_num)
  have hPR2 : (608118127/312500000) ≤ PRe2 9 σ t ∧ PRe2 9 σ t ≤ (51038608303/10000000000) := PRe2_encl 9 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (557655193/250000000) ≤ PIm2 9 σ t ∧ PIm2 9 σ t ≤ (201339311/40000000) := PIm2_encl 9 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (608118127/312500000)^2 ≤ PRe2 9 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (557655193/250000000)^2 ≤ PIm2 9 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 9 σ t (23/32) (3/4) (3503/256) (1729133/8388608) (608118127/312500000) (557655193/250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp9.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (14039/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (14039/1024) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4865546633946774263/512000000000000000) := imul_nn (1214047286749113021/128000000000000000) (4865546633946774263/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3357077/1048576) (3376747/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (411/128) (9835/1048576) (by norm_num) hx2
  have hc2r : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246128547/1250000000) := cos_encl2 _ (411/128) (isub (-1996493001/2000000000) (-1246128547/1250000000) (imul_py (-1995193219/2000000000) (-4987763643/5000000000) pt110.1 hd2.1 (by norm_num)) (imul_nx (-649891/1000000000) (649891/1000000000) pt110.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-149823477/2500000000) := sin_encl2 _ (411/128) (iadd (-786461279/10000000000) (-149823477/2500000000) (imul_py (-692892833/10000000000) (-346431177/5000000000) pt110.2 hd2.1 (by norm_num)) (imul_nx (-46784223/5000000000) (46784223/5000000000) pt110.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1246128547/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-149823477/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6472829127/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1265120261/2000000000) := imul_px (-6472829127/10000000000) (-1265120261/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-509957157/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-380267181/10000000000) := imul_px (-509957157/10000000000) (-380267181/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3527170873/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (734879739/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-509957157/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-380267181/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15423417920624076961/1024000000000000000) := imul_nn (1924219423600562267/128000000000000000) (15423417920624076961/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2586155/1048576) (2616789/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5081/2048) (15317/1048576) (by norm_num) hx3
  have hc3r : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1951386813/2500000000) := cos_encl2 _ (5081/2048) (isub (-1996414389/2500000000) (-1951386813/2500000000) (imul_py (-1974005903/2500000000) (-1973795299/2500000000) pt111.1 hd3.1 (by norm_num)) (imul_px (-11204243/1250000000) (11204243/1250000000) pt111.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6251529257/10000000000) := sin_encl2 _ (5081/2048) (iadd (6020193377/10000000000) (6251529257/10000000000) (imul_nn (3067766993/5000000000) (767023581/1250000000) pt111.2 hd3.1 (by norm_num)) (imul_nx (-115340609/10000000000) (115340609/10000000000) pt111.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1951386813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6251529257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-803785187/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1897852251/5000000000) := imul_px (-803785187/2000000000) (-1897852251/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1463758681/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (393274331/1250000000) := imul_nn (1463758681/5000000000) (393274331/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-245877531/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-121305807/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (483512041/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2765927467/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (973109326788731521/51200000000000000) := imul_nn (2428094573499854937/128000000000000000) (973109326788731521/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31425/262144) (41023/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (283/2048) (4799/262144) (by norm_num) hx4
  have hc4r : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (620618423/625000000) := cos_encl2 _ (283/2048) (isub (9877802113/10000000000) (620618423/625000000) (imul_nn (1980603717/2000000000) (1238084787/1250000000) pt112.1 hd4.1 (by norm_num)) (imul_px (-3152059/1250000000) (3152059/1250000000) pt112.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1558764803/10000000000) := sin_encl2 _ (283/2048) (iadd (5979447/50000000) (1558764803/10000000000) (imul_nn (1377211693/10000000000) (137744251/1000000000) pt112.2 hd4.1 (by norm_num)) (imul_px (-181322293/10000000000) (181322293/10000000000) pt112.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (620618423/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1558764803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3977024999/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4175007999/10000000000) := imul_nn (3977024999/10000000000) (4175007999/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (481491933/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (65538011/1000000000) := imul_nn (481491933/10000000000) (65538011/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (3485269937/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (253356387/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1449526069/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3421307577/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2259489885267482461/102400000000000000) := imul_nn (5637861007253384001/256000000000000000) (2259489885267482461/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3327019/1048576) (3371989/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3271/1024) (22485/1048576) (by norm_num) hx5
  have hc5r : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246561671/1250000000) := cos_encl2 _ (3271/1024) (isub (-1249674831/1250000000) (-1246561671/1250000000) (imul_py (-1997218791/2000000000) (-9983798061/10000000000) pt113.1 hd5.1 (by norm_num)) (imul_nx (-11304693/10000000000) (11304693/10000000000) pt113.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889557/156250000) := sin_encl2 _ (3271/1024) (iadd (-741323811/10000000000) (-4889557/156250000) (imul_py (-527188333/10000000000) (-263533563/5000000000) pt113.2 hd5.1 (by norm_num)) (imul_nx (-107067739/5000000000) (107067739/5000000000) pt113.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1246561671/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4889557/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-73124169/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3468202727/10000000000) := imul_px (-73124169/200000000) (-3468202727/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-54222793/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-21766079/2000000000) := imul_px (-54222793/2000000000) (-21766079/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-170938513/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (117099893/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2627938173/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1656238591/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5030902237701031771/204800000000000000) := imul_nn (6276533420702604863/256000000000000000) (5030902237701031771/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2971743/524288) (2996641/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11657/2048) (12449/524288) (by norm_num) hx6
  have hc6r : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8434578667/10000000000) := cos_encl2 _ (11657/2048) (isub (2041879477/2500000000) (8434578667/10000000000) (imul_nn (4149939039/5000000000) (8302218497/10000000000) pt114.1 hd6.1 (by norm_num)) (imul_nx (-13236017/1000000000) (13236017/1000000000) pt114.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343906759/2500000000) := sin_encl2 _ (11657/2048) (iadd (-1442865973/2500000000) (-1343906759/2500000000) (imul_py (-2787165587/5000000000) (-2786379877/5000000000) pt114.2 hd6.1 (by norm_num)) (imul_px (-98566359/5000000000) (98566359/5000000000) pt114.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8434578667/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1343906759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (630040047/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1376223781/5000000000) := imul_nn (630040047/2500000000) (1376223781/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-470849/2500000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-207337183/1250000000) := imul_px (-470849/2500000) (-207337183/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (93968867/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3337947027/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (744542173/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (826889859/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6829658145650011989/256000000000000000) := imul_nn (6816523252137489637/256000000000000000) (6829658145650011989/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1566887/1048576) (1620825/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3113/2048) (26969/1048576) (by norm_num) hx7
  have hc7r : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30576589/400000000) := cos_encl2 _ (3113/2048) (isub (250516979/10000000000) (30576589/400000000) (imul_nn (101476383/2000000000) (507549789/10000000000) pt115.1 hd7.1 (by norm_num)) (imul_px (-32108117/1250000000) (32108117/1250000000) pt115.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000033071/2000000000) := sin_encl2 _ (3113/2048) (iadd (2492688529/2500000000) (2000033071/2000000000) (imul_nn (2495952029/2500000000) (1997422271/2000000000) pt115.2 hd7.1 (by norm_num)) (imul_px (-6527/5000000) (6527/5000000) pt115.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (30576589/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2000033071/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (34931027/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (226538999/10000000000) := imul_nn (34931027/5000000000) (226538999/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2780559517/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (148180521/500000000) := imul_nn (2780559517/10000000000) (148180521/500000000) hp7 hs7 (by norm_num)
  have hS7 : (2419083729/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1782243013/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (352510169/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2308695069/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29193279803655726353/1024000000000000000) := imul_nn (7284283720501190203/256000000000000000) (29193279803655726353/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482833/1048576) (3540783/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6859/2048) (28975/1048576) (by norm_num) hx8
  have hc8r : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1215595071/1250000000) := cos_encl2 _ (6859/2048) (isub (-9842366479/10000000000) (-1215595071/1250000000) (imul_py (-4892715741/5000000000) (-1956339113/2000000000) pt116.1 hd8.1 (by norm_num)) (imul_nx (-56934997/10000000000) (56934997/10000000000) pt116.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-894617689/5000000000) := sin_encl2 _ (6859/2048) (iadd (-116540903/500000000) (-894617689/5000000000) (imul_py (-2060420037/10000000000) (-2059633401/10000000000) pt116.2 hd8.1 (by norm_num)) (imul_nx (-270398023/10000000000) (270398023/10000000000) pt116.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1215595071/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-894617689/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1341647697/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2484424941/10000000000) := imul_px (-1341647697/5000000000) (-2484424941/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-127088813/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-457103387/10000000000) := imul_px (-127088813/2000000000) (-457103387/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-52842333/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (216012217/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (23117261/80000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (4160286751/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1924219423601374963/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30846835841235701329/1024000000000000000) := imul_nn (1924219423601374963/64000000000000000) (30846835841235701329/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5172311/1048576) (5233577/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5081/1024) (30633/1048576) (by norm_num) hx9
  have hc9r : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (688132307/2500000000) := cos_encl2 _ (5081/1024) (isub (2185292549/10000000000) (688132307/2500000000) (imul_nn (2468384001/10000000000) (154339861/625000000) pt117.1 hd9.1 (by norm_num)) (imul_nx (-70772863/2500000000) (70772863/2500000000) pt117.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1201752633/1250000000) := sin_encl2 _ (5081/1024) (iadd (-9762440013/10000000000) (-1201752633/1250000000) (imul_py (-9690298091/10000000000) (-4843081493/5000000000) pt117.2 hd9.1 (by norm_num)) (imul_px (-36070961/5000000000) (36070961/5000000000) pt117.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (688132307/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1201752633/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (516758569/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (348578557/5000000000) := imul_nn (516758569/10000000000) (348578557/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2472618431/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-454687659/2000000000) := imul_px (-2472618431/10000000000) (-454687659/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (31568363/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1777218199/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (208519597/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (235856057/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (806595558075486433/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16162996060277967291/512000000000000000) := imul_nn (806595558075486433/25600000000000000) (16162996060277967291/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (96163/1048576) (159837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (125/1024) (31837/1048576) (by norm_num) hx10
  have hc10r : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992511567/2000000000) := cos_encl2 _ (125/1024) (isub (4942020251/5000000000) (1992511567/2000000000) (imul_nn (992101167/1000000000) (9925586667/10000000000) pt118.1 hd10.1 (by norm_num)) (imul_px (-1155349/312500000) (1155349/312500000) pt118.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519035679/10000000000) := sin_encl2 _ (125/1024) (iadd (457875263/5000000000) (1519035679/10000000000) (imul_nn (1217112471/10000000000) (608836867/5000000000) pt118.2 hd10.1 (by norm_num)) (imul_px (-60272389/2000000000) (60272389/2000000000) pt118.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1992511567/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519035679/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2181143469/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (295312003/1250000000) := imul_nn (2181143469/10000000000) (295312003/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (25260207/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (180110159/5000000000) := imul_nn (25260207/1250000000) (180110159/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2433690373/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4139714223/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (12382417/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1123534387/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (4199913570304705651/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33664051734828853257/1024000000000000000) := imul_nn (4199913570304705651/128000000000000000) (33664051734828853257/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1463701/1048576) (1530475/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (731/512) (33387/1048576) (by norm_num) hx11
  have hc11r : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (870447479/5000000000) := cos_encl2 _ (731/512) (isub (277467829/2500000000) (870447479/5000000000) (imul_nn (1425021779/10000000000) (285148899/2000000000) pt119.1 hd11.1 (by norm_num)) (imul_px (-315150463/10000000000) (315150463/10000000000) pt119.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (397729479/400000000) := sin_encl2 _ (731/512) (iadd (9847427391/10000000000) (397729479/400000000) (imul_nn (9892823559/10000000000) (9897840807/10000000000) pt119.2 hd11.1 (by norm_num)) (imul_px (-5674521/1250000000) (5674521/1250000000) pt119.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (870447479/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (397729479/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (230069121/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (194478873/5000000000) := imul_nn (230069121/10000000000) (194478873/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (127581737/625000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (34711843/156250000) := imul_nn (127581737/625000000) (34711843/156250000) hp11 hs11 (by norm_num)
  have hS11 : (1331879747/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4528671969/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1330214321/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2234313363/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp121 rp122 h1 h2
  have hx12r : (8704627994204081689/256000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (34885604456386268827/1024000000000000000) := imul_nn (8704627994204081689/256000000000000000) (34885604456386268827/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (169491/65536) (173805/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (1341/512) (2157/65536) (by norm_num) hx12
  have hc12r : (-1766044229/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-849704917/1000000000) := cos_encl2 _ (1341/512) (isub (-1766044229/2000000000) (-849704917/1000000000) (imul_py (-4332991039/5000000000) (-8661288237/10000000000) pt120.1 hd12.1 (by norm_num)) (imul_px (-164239067/10000000000) (164239067/10000000000) pt120.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (940427501/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2637645433/5000000000) := sin_encl2 _ (1341/512) (iadd (940427501/2000000000) (2637645433/5000000000) (imul_nn (623420347/1250000000) (998013119/2000000000) pt120.2 hd12.1 (by norm_num)) (imul_nx (-285225271/10000000000) (285225271/10000000000) pt120.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1766044229/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-849704917/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (940427501/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2637645433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-373691811/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1663623521/10000000000) := imul_px (-373691811/2000000000) (-1663623521/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (920623901/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (34882567/312500000) := imul_nn (920623901/10000000000) (34882567/312500000) hp12 hs12 (by norm_num)
  have hS12 : (795300439/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (22383191/78125000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3581052543/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (558486887/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp124 rp125 h1 h2
  have hx13r : (8985017599184478297/256000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3600932402941505477/102400000000000000) := imul_nn (8985017599184478297/256000000000000000) (3600932402941505477/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (3860641/1048576) (3931999/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (3805/1024) (35679/1048576) (by norm_num) hx13
  have hc13r : (-268154569/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-512902183/625000000) := cos_encl2 _ (3805/1024) (isub (-268154569/312500000) (-512902183/625000000) (imul_py (-8396120781/10000000000) (-1678252071/2000000000) pt123.1 hd13.1 (by norm_num)) (imul_nx (-184825427/10000000000) (184825427/10000000000) pt123.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-571755249/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2571516389/5000000000) := sin_encl2 _ (3805/1024) (iadd (-571755249/1000000000) (-2571516389/5000000000) (imul_py (-5431864859/10000000000) (-5428720409/10000000000) pt123.2 hd13.1 (by norm_num)) (imul_nx (-285687631/10000000000) (285687631/10000000000) pt123.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-268154569/312500000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-512902183/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-571755249/1000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2571516389/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-345422701/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-152450481/1000000000) := imul_px (-345422701/2000000000) (-152450481/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1150789421/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-119427289/1250000000) := imul_px (-1150789421/10000000000) (-119427289/1250000000) hp13 hs13 (by norm_num)
  have hS13 : (-465906533/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (670271819/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1215131561/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2314725279/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-100540773/2000000000) (3494299/100000000) hM hS13 (by norm_num)
  have e2 := imul_nn (33254733267/10000000000) (63469586313/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-4490495113/2000000000) (-1981856253/1000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (10299553837/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (44000453683/10000000000) := iadd (10299553837/10000000000) (44000453683/10000000000) (iadd (16376014701/5000000000) (63819016213/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-399222523/312500000) (1148675057/625000000) hT hS13 (by norm_num)
  have f2 := imul_py (-43401099/250000000) (-208850737/2500000000) hM hI13 (by norm_num)
  have f3 := icmul (-14960262473/10000000000) (-1552554757/1250000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (120180067/2500000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (7015021469/2000000000) := isub (120180067/2500000000) (7015021469/2000000000) (isub (-2984929447/2500000000) (2514355609/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (32753033/625000000) (129533513/2000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-1577727801/1000000000) (-6536778021/5000000000) hT hi13 (by norm_num)
  have hY := iadd (-7626614741/5000000000) (-12425888477/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-23678658689/10000000000) (-20860704489/10000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (82106261/2500000000) (431546033/10000000000) hM hi13 (by norm_num)
  have hYI := isub (-12055102361/5000000000) (-21189129533/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-63/256) (-55/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-941045613289/5000000000) (-37491116333/200000000) hm hsq (by norm_num)
  have hwi := imul_nn (3503/1024) (4284362793/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (285776935909/10000000000) (325058517507/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-2465199689/5000000000) (-326838901/1000000000) hwi hi13 (by norm_num)
  have hZ := iadd (280846536531/10000000000) (321790128497/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7399580841/10000000000) (-2607588061/5000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (179098495409/10000000000) (216589067291/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-55997162033/2500000000) (-184313671531/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9156398193/5000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (26844912829/5000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (4819730183/5000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (11487177953/2500000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9156398193/5000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (4819730183/5000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (5/8) (21/32) (14039/1024) (1688401/8388608) (9156398193/5000000000) (4819730183/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (14039/1024) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14039/1024) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp127 rp128 h1 h2
  have hx2r : (4865546633933998773/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (4865546633933998773/512000000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3376241/1048576) (3395471/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6613/2048) (9615/1048576) (by norm_num) hx2
  have hc2r : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953396841/10000000000) := cos_encl2 _ (6613/2048) (isub (-398793029/400000000) (-9953396841/10000000000) (imul_py (-2490455171/2500000000) (-4980700941/5000000000) pt126.1 hd2.1 (by norm_num)) (imul_nx (-8005041/10000000000) (8005041/10000000000) pt126.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-781617409/10000000000) := sin_encl2 _ (6613/2048) (iadd (-241086377/2500000000) (-781617409/10000000000) (imul_py (-87299981/1000000000) (-872963107/10000000000) pt126.2 hd2.1 (by norm_num)) (imul_nx (-45672849/5000000000) (45672849/5000000000) pt126.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953396841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-781617409/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3232316783/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-798056949/1250000000) := imul_px (-3232316783/5000000000) (-798056949/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-312650417/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-125339161/2500000000) := imul_px (-312650417/5000000000) (-125339161/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1767683217/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (451943051/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-312650417/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-125339161/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp130 rp131 h1 h2
  have hx3r : (7711708960299255971/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (7711708960299255971/512000000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2616783/1048576) (2647601/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5141/2048) (15409/1048576) (by norm_num) hx3
  have hc3r : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399238719/500000000) := cos_encl2 _ (5141/2048) (isub (-8159115381/10000000000) (-399238719/500000000) (imul_py (-1614476137/2000000000) (-2017877269/2500000000) pt129.1 hd3.1 (by norm_num)) (imul_px (-10841837/1250000000) (10841837/1250000000) pt129.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6020884731/10000000000) := sin_encl2 _ (5141/2048) (iadd (1156599493/2000000000) (6020884731/10000000000) (imul_nn (1475405613/2500000000) (184445617/312500000) pt129.2 hd3.1 (by norm_num)) (imul_nx (-118624987/10000000000) (118624987/10000000000) pt129.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-399238719/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6020884731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1026555427/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-790017503/2000000000) := imul_px (-1026555427/2500000000) (-790017503/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1430431531/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1515059319/5000000000) := imul_nn (1430431531/5000000000) (1515059319/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-285427637/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-334543107/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (558890557/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1264380997/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp133 rp134 h1 h2
  have hx4r : (9731093267874525681/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (9731093267874525681/512000000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (41021/262144) (50627/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (179/1024) (4803/262144) (by norm_num) hx4
  have hc4r : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (617466881/625000000) := cos_encl2 _ (179/1024) (isub (9814087519/10000000000) (617466881/625000000) (imul_nn (4922976179/5000000000) (9847605257/10000000000) pt132.1 hd4.1 (by norm_num)) (imul_px (-31864839/10000000000) (31864839/10000000000) pt132.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (239948223/1250000000) := sin_encl2 _ (179/1024) (iadd (1558438399/10000000000) (239948223/1250000000) (imul_nn (869433067/5000000000) (1739158049/10000000000) pt132.2 hd4.1 (by norm_num)) (imul_px (-36085547/2000000000) (36085547/2000000000) pt132.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (617466881/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (239948223/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (807579089/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1038451757/2500000000) := imul_nn (807579089/2000000000) (1038451757/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (320600937/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (807086701/10000000000) := imul_nn (320600937/5000000000) (807086701/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3467040171/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3819263921/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1438382051/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (667169739/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp136 rp137 h1 h2
  have hx5r : (22594898852649231513/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (22594898852649231513/1024000000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3371609/1048576) (3416487/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6629/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1241508811/1250000000) := cos_encl2 _ (6629/2048) (isub (-9975043057/10000000000) (-1241508811/1250000000) (imul_py (-9954696433/10000000000) (-1244052139/1250000000) pt135.1 hd5.1 (by norm_num)) (imul_nx (-79479/39062500) (79479/39062500) pt135.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-46097243/625000000) := sin_encl2 _ (6629/2048) (iadd (-1163824607/10000000000) (-46097243/625000000) (imul_py (-9507991/100000000) (-190116279/2000000000) pt135.2 hd5.1 (by norm_num)) (imul_nx (-213025507/10000000000) (213025507/10000000000) pt135.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1241508811/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-46097243/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3648032653/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3542109497/10000000000) := imul_px (-3648032653/10000000000) (-3542109497/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-212814629/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-26303717/1000000000) := imul_px (-212814629/5000000000) (-26303717/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-90496241/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (34644303/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (612783711/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (122912461/400000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp139 rp140 h1 h2
  have hx6r : (25154511188479551719/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (25154511188479551719/1024000000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5993025/1048576) (6043071/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5877/1024) (25023/1048576) (by norm_num) hx6
  have hc6r : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1085040417/1250000000) := cos_encl2 _ (5877/1024) (isub (8430896291/10000000000) (1085040417/1250000000) (imul_nn (1069298947/1250000000) (8556828051/10000000000) pt138.1 hd6.1 (by norm_num)) (imul_nx (-24699057/2000000000) (24699057/2000000000) pt138.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4969334737/10000000000) := sin_encl2 _ (5877/1024) (iadd (-5379205009/10000000000) (-4969334737/10000000000) (imul_py (-64687583/125000000) (-2586766553/5000000000) pt138.2 hd6.1 (by norm_num)) (imul_px (-204198369/10000000000) (204198369/10000000000) pt138.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1085040417/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4969334737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1337643447/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (708160293/2500000000) := imul_nn (1337643447/5000000000) (708160293/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1755390553/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1576866283/10000000000) := imul_px (-1755390553/10000000000) (-1576866283/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (623573603/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (777448899/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (695744291/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (747972621/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp142 rp143 h1 h2
  have hx7r : (27318632582574426781/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (27318632582574426781/1024000000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1620687/1048576) (1674545/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1609/1024) (26929/1048576) (by norm_num) hx7
  have hc7r : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (50377839/2000000000) := cos_encl2 _ (1609/1024) (isub (-261742283/10000000000) (50377839/2000000000) (imul_py (-4927357/10000000000) (-4925731/10000000000) pt141.1 hd7.1 (by norm_num)) (imul_px (-128407463/5000000000) (128407463/5000000000) pt141.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000125329/10000000000) := sin_encl2 _ (1609/1024) (iadd (2499143637/2500000000) (10000125329/10000000000) (imul_nn (999670109/1000000000) (9999998787/10000000000) pt141.2 hd7.1 (by norm_num)) (imul_nx (-63271/5000000000) (63271/5000000000) pt141.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (50377839/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10000125329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-38784467/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (7464891/1000000000) := imul_px (-38784467/5000000000) (7464891/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (2873822963/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1481799279/5000000000) := imul_nn (2873822963/10000000000) (1481799279/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1208362739/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1592222253/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1784783627/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (22297719/50000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp145 rp146 h1 h2
  have hx8r : (29193279803630091139/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (29193279803630091139/1024000000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1770163/524288) (1798989/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6971/2048) (14413/524288) (by norm_num) hx8
  have hc8r : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1916653649/2000000000) := cos_encl2 _ (6971/2048) (isub (-304045027/312500000) (-1916653649/2000000000) (imul_py (-9658179309/10000000000) (-48272649/50000000) pt144.1 hd8.1 (by norm_num)) (imul_nx (-14252311/2000000000) (14252311/2000000000) pt144.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1162862501/5000000000) := sin_encl2 _ (6971/2048) (iadd (-357215389/1250000000) (-1162862501/5000000000) (imul_py (-1296106907/5000000000) (-25912343/100000000) pt144.2 hd8.1 (by norm_num)) (imul_nx (-132754649/5000000000) (132754649/5000000000) pt144.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1916653649/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1162862501/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-165781801/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-632282783/2500000000) := imul_px (-165781801/625000000) (-632282783/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-389546319/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-153446177/2500000000) := imul_px (-389546319/5000000000) (-153446177/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-117891669/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (327656687/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (348809327/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (961439773/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp148 rp149 h1 h2
  have hx9r : (7711708960302513019/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15453080452411901663/512000000000000000) := imul_nn (7711708960302513019/256000000000000000) (15453080452411901663/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5233419/1048576) (5294325/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10281/2048) (30453/1048576) (by norm_num) hx9
  have hc9r : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3304800949/10000000000) := cos_encl2 _ (10281/2048) (isub (42967931/156250000) (3304800949/10000000000) (imul_nn (302673577/1000000000) (3028012763/10000000000) pt147.1 hd9.1 (by norm_num)) (imul_nx (-138394093/5000000000) (138394093/5000000000) pt147.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1887715521/2000000000) := sin_encl2 _ (10281/2048) (iadd (-4809238727/5000000000) (-1887715521/2000000000) (imul_py (-595658573/625000000) (-9526517891/10000000000) pt147.2 hd9.1 (by norm_num)) (imul_px (-43970143/5000000000) (43970143/5000000000) pt147.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3304800949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1887715521/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (134599227/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (167407159/2000000000) := imul_nn (134599227/2000000000) (167407159/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2436155777/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-57747703/250000000) := imul_px (-2436155777/10000000000) (-57747703/250000000) hp9 hs9 (by norm_num)
  have hS9 : (437212797/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1492349169/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (354318839/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (383962743/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp151 rp152 h1 h2
  have hx10r : (3232599212053027129/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8097040479516699477/256000000000000000) := imul_nn (3232599212053027129/102400000000000000) (8097040479516699477/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159477/1048576) (223499/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (187/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9889157851/10000000000) := cos_encl2 _ (187/1024) (isub (1954739043/2000000000) (9889157851/10000000000) (imul_nn (9829135367/10000000000) (9833717699/10000000000) pt150.1 hd10.1 (by norm_num)) (imul_px (-6930019/1250000000) (6930019/1250000000) pt150.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (264530377/1250000000) := sin_encl2 _ (187/1024) (iadd (757493979/5000000000) (264530377/1250000000) (imul_nn (907596183/5000000000) (113502413/625000000) pt150.2 hd10.1 (by norm_num)) (imul_px (-37525551/1250000000) (37525551/1250000000) pt150.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9889157851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (264530377/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1117901297/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (469018027/2000000000) := imul_nn (1117901297/5000000000) (469018027/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (86641079/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (501840571/10000000000) := imul_nn (86641079/2500000000) (501840571/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2673015391/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (479679913/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (140176631/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2037691543/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp154 rp155 h1 h2
  have hx11r : (16832025867401587963/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16864397453597216679/512000000000000000) := imul_nn (16832025867401587963/512000000000000000) (16864397453597216679/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1529965/1048576) (1596307/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3053/2048) (33171/1048576) (by norm_num) hx11
  have hc11r : (484151367/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115210973/10000000000) := cos_encl2 _ (3053/2048) (isub (484151367/10000000000) (1115210973/10000000000) (imul_nn (799481053/10000000000) (799881287/10000000000) pt153.1 hd11.1 (by norm_num)) (imul_px (-157664843/5000000000) (157664843/5000000000) pt153.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (993766683/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9993261873/10000000000) := sin_encl2 _ (3053/2048) (iadd (993766683/1000000000) (9993261873/10000000000) (imul_nn (498148527/500000000) (9967958163/10000000000) pt153.2 hd11.1 (by norm_num)) (imul_px (-2530371/1000000000) (2530371/1000000000) pt153.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (484151367/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1115210973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (993766683/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9993261873/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (52096521/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (62291229/2500000000) := imul_nn (52096521/5000000000) (62291229/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2138661197/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (446546943/2000000000) := imul_nn (2138661197/10000000000) (446546943/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (2777208433/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (204330211/500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (88735761/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2135213129/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1532476583/10000000000) (-12475741/125000000) hM hS11 (by norm_num)
  have e2 := imul_nn (19465021073/5000000000) (29329988157/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (573061731/5000000000) (685203519/2500000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (1541747561/400000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (6040273111/1000000000) := iadd (1541747561/400000000) (6040273111/1000000000) (iadd (37397565563/10000000000) (28830958517/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (38075419131/10000000000) (56134936483/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-1601409847/10000000000) (-1020461251/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (23525273167/10000000000) (4912016373/2000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (14535798517/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (34211073163/10000000000) := isub (14535798517/10000000000) (34211073163/10000000000) (isub (19547940191/5000000000) (5773634633/1000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-23359211/2500000000) (-18722187/5000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (29320961469/10000000000) (15334788331/5000000000) hT hi11 (by norm_num)
  have hY := iadd (233820197/80000000) (478627067/156250000) u1 u2 (by norm_num)
  have v1 := imul_nn (285696507/2000000000) (855652761/2500000000) hT hr11 (by norm_num)
  have v2 := imul_py (-837275519/10000000000) (-768581367/10000000000) hM hi11 (by norm_num)
  have hYI := isub (1098531951/5000000000) (4259886563/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-123/512) (-115/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1889269447327/10000000000) (-1881876382827/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (34274902343/10000000000) (9658355713/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-9414793263/2000000000) (-19607842499/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (7330240367/10000000000) (8625818437/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-9935931487/2500000000) (-5491012031/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (357120633/10000000000) (240652339/2500000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-52727968513/1250000000) (-1609878399/40000000) hw hi11 (by norm_num)
  have hZI := isub (402826720383/10000000000) (21139317873/500000000) g3 g4 (by norm_num)
  have hPR2 : (716454189/312500000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (45705771647/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (15457572813/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (36315468163/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (716454189/312500000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (15457572813/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (5/8) (41/64) (7033/512) (3748433/16777216) (716454189/312500000) (15457572813/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (14039/1024) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14039/1024) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp156 rp157 h1 h2
  have hx2r : (4865546633933998773/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (4865546633933998773/512000000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3376241/1048576) (3395471/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6613/2048) (9615/1048576) (by norm_num) hx2
  have hc2r : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953396841/10000000000) := cos_encl2 _ (6613/2048) (isub (-398793029/400000000) (-9953396841/10000000000) (imul_py (-2490455171/2500000000) (-4980700941/5000000000) pt126.1 hd2.1 (by norm_num)) (imul_nx (-8005041/10000000000) (8005041/10000000000) pt126.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-781617409/10000000000) := sin_encl2 _ (6613/2048) (iadd (-241086377/2500000000) (-781617409/10000000000) (imul_py (-87299981/1000000000) (-872963107/10000000000) pt126.2 hd2.1 (by norm_num)) (imul_nx (-45672849/5000000000) (45672849/5000000000) pt126.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953396841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-781617409/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6394996623/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-63156827/100000000) := imul_px (-6394996623/10000000000) (-63156827/100000000) hp2 hc2 (by norm_num)
  have hi2 : (-618565103/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-247978033/5000000000) := imul_px (-618565103/10000000000) (-247978033/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3605003377/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (36843173/100000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-618565103/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-247978033/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp158 rp159 h1 h2
  have hx3r : (7711708960299255971/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (7711708960299255971/512000000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2616783/1048576) (2647601/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5141/2048) (15409/1048576) (by norm_num) hx3
  have hc3r : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399238719/500000000) := cos_encl2 _ (5141/2048) (isub (-8159115381/10000000000) (-399238719/500000000) (imul_py (-1614476137/2000000000) (-2017877269/2500000000) pt129.1 hd3.1 (by norm_num)) (imul_px (-10841837/1250000000) (10841837/1250000000) pt129.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6020884731/10000000000) := sin_encl2 _ (5141/2048) (iadd (1156599493/2000000000) (6020884731/10000000000) (imul_nn (1475405613/2500000000) (184445617/312500000) pt129.2 hd3.1 (by norm_num)) (imul_nx (-118624987/10000000000) (118624987/10000000000) pt129.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-399238719/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6020884731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4036336869/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1941429799/5000000000) := imul_px (-4036336869/10000000000) (-1941429799/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (703043259/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2978548273/10000000000) := imul_nn (703043259/2500000000) (2978548273/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-107833373/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-99271149/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2193607933/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2482592207/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp160 rp161 h1 h2
  have hx4r : (9731093267874525681/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (9731093267874525681/512000000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (41021/262144) (50627/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (179/1024) (4803/262144) (by norm_num) hx4
  have hc4r : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (617466881/625000000) := cos_encl2 _ (179/1024) (isub (9814087519/10000000000) (617466881/625000000) (imul_nn (4922976179/5000000000) (9847605257/10000000000) pt132.1 hd4.1 (by norm_num)) (imul_px (-31864839/10000000000) (31864839/10000000000) pt132.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (239948223/1250000000) := sin_encl2 _ (179/1024) (iadd (1558438399/10000000000) (239948223/1250000000) (imul_nn (869433067/5000000000) (1739158049/10000000000) pt132.2 hd4.1 (by norm_num)) (imul_px (-36085547/2000000000) (36085547/2000000000) pt132.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (617466881/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (239948223/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (493921509/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4064799313/10000000000) := imul_nn (493921509/1250000000) (4064799313/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (19608197/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (789792459/10000000000) := imul_nn (19608197/312500000) (789792459/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (176001929/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (773251403/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2821070237/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1636192333/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp162 rp163 h1 h2
  have hx5r : (22594898852649231513/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (22594898852649231513/1024000000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3371609/1048576) (3416487/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6629/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1241508811/1250000000) := cos_encl2 _ (6629/2048) (isub (-9975043057/10000000000) (-1241508811/1250000000) (imul_py (-9954696433/10000000000) (-1244052139/1250000000) pt135.1 hd5.1 (by norm_num)) (imul_nx (-79479/39062500) (79479/39062500) pt135.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-46097243/625000000) := sin_encl2 _ (6629/2048) (iadd (-1163824607/10000000000) (-46097243/625000000) (imul_py (-9507991/100000000) (-190116279/2000000000) pt135.2 hd5.1 (by norm_num)) (imul_nx (-213025507/10000000000) (213025507/10000000000) pt135.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1241508811/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-46097243/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-355743793/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3454144583/10000000000) := imul_px (-355743793/1000000000) (-3454144583/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-415059241/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-64126223/2500000000) := imul_px (-415059241/10000000000) (-64126223/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-747987/200000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (25757027/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (601502749/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1507939887/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp164 rp165 h1 h2
  have hx6r : (25154511188479551719/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (25154511188479551719/1024000000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5993025/1048576) (6043071/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5877/1024) (25023/1048576) (by norm_num) hx6
  have hc6r : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1085040417/1250000000) := cos_encl2 _ (5877/1024) (isub (8430896291/10000000000) (1085040417/1250000000) (imul_nn (1069298947/1250000000) (8556828051/10000000000) pt138.1 hd6.1 (by norm_num)) (imul_nx (-24699057/2000000000) (24699057/2000000000) pt138.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4969334737/10000000000) := sin_encl2 _ (5877/1024) (iadd (-5379205009/10000000000) (-4969334737/10000000000) (imul_py (-64687583/125000000) (-2586766553/5000000000) pt138.2 hd6.1 (by norm_num)) (imul_px (-204198369/10000000000) (204198369/10000000000) pt138.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1085040417/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4969334737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2601427927/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2754437521/10000000000) := imul_nn (2601427927/10000000000) (2754437521/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1706927673/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1533332367/10000000000) := imul_px (-1706927673/10000000000) (-1533332367/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2564028577/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3166549953/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (699083323/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1482547407/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp166 rp167 h1 h2
  have hx7r : (27318632582574426781/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (27318632582574426781/1024000000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1620687/1048576) (1674545/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1609/1024) (26929/1048576) (by norm_num) hx7
  have hc7r : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (50377839/2000000000) := cos_encl2 _ (1609/1024) (isub (-261742283/10000000000) (50377839/2000000000) (imul_py (-4927357/10000000000) (-4925731/10000000000) pt141.1 hd7.1 (by norm_num)) (imul_px (-128407463/5000000000) (128407463/5000000000) pt141.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000125329/10000000000) := sin_encl2 _ (1609/1024) (iadd (2499143637/2500000000) (10000125329/10000000000) (imul_nn (999670109/1000000000) (9999998787/10000000000) pt141.2 hd7.1 (by norm_num)) (imul_nx (-63271/5000000000) (63271/5000000000) pt141.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (50377839/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10000125329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-587859/78125000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (1131459/156250000) := imul_px (-587859/78125000) (1131459/156250000) hp7 hc7 (by norm_num)
  have hi7 : (2787760101/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1437423363/5000000000) := imul_nn (2787760101/10000000000) (1437423363/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (19910261/80000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3238963329/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (108963857/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4357394133/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp168 rp169 h1 h2
  have hx8r : (29193279803630091139/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (29193279803630091139/1024000000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1770163/524288) (1798989/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6971/2048) (14413/524288) (by norm_num) hx8
  have hc8r : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1916653649/2000000000) := cos_encl2 _ (6971/2048) (isub (-304045027/312500000) (-1916653649/2000000000) (imul_py (-9658179309/10000000000) (-48272649/50000000) pt144.1 hd8.1 (by norm_num)) (imul_nx (-14252311/2000000000) (14252311/2000000000) pt144.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1162862501/5000000000) := sin_encl2 _ (6971/2048) (iadd (-357215389/1250000000) (-1162862501/5000000000) (imul_py (-1296106907/5000000000) (-25912343/100000000) pt144.2 hd8.1 (by norm_num)) (imul_nx (-132754649/5000000000) (132754649/5000000000) pt144.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1916653649/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1162862501/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1283855307/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-244827731/1000000000) := imul_px (-1283855307/5000000000) (-244827731/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-377092891/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-297081309/5000000000) := imul_px (-377092891/5000000000) (-297081309/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-78927989/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (790686019/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1366328821/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (752646303/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp170 rp171 h1 h2
  have hx9r : (7711708960302513019/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15453080452411901663/512000000000000000) := imul_nn (7711708960302513019/256000000000000000) (15453080452411901663/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5233419/1048576) (5294325/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10281/2048) (30453/1048576) (by norm_num) hx9
  have hc9r : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3304800949/10000000000) := cos_encl2 _ (10281/2048) (isub (42967931/156250000) (3304800949/10000000000) (imul_nn (302673577/1000000000) (3028012763/10000000000) pt147.1 hd9.1 (by norm_num)) (imul_nx (-138394093/5000000000) (138394093/5000000000) pt147.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1887715521/2000000000) := sin_encl2 _ (10281/2048) (iadd (-4809238727/5000000000) (-1887715521/2000000000) (imul_py (-595658573/625000000) (-9526517891/10000000000) pt147.2 hd9.1 (by norm_num)) (imul_px (-43970143/5000000000) (43970143/5000000000) pt147.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3304800949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1887715521/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (26011327/400000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (20219667/250000000) := imul_nn (26011327/400000000) (20219667/250000000) hp9 hc9 (by norm_num)
  have hi9 : (-2353937973/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-278993873/1250000000) := imul_px (-2353937973/10000000000) (-278993873/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (285677593/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1599472699/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (378719669/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1531280531/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp172 rp173 h1 h2
  have hx10r : (3232599212053027129/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8097040479516699477/256000000000000000) := imul_nn (3232599212053027129/102400000000000000) (8097040479516699477/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159477/1048576) (223499/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (187/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9889157851/10000000000) := cos_encl2 _ (187/1024) (isub (1954739043/2000000000) (9889157851/10000000000) (imul_nn (9829135367/10000000000) (9833717699/10000000000) pt150.1 hd10.1 (by norm_num)) (imul_px (-6930019/1250000000) (6930019/1250000000) pt150.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (264530377/1250000000) := sin_encl2 _ (187/1024) (iadd (757493979/5000000000) (264530377/1250000000) (imul_nn (907596183/5000000000) (113502413/625000000) pt150.2 hd10.1 (by norm_num)) (imul_px (-37525551/1250000000) (37525551/1250000000) pt150.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9889157851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (264530377/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (431358643/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (452443689/2000000000) := imul_nn (431358643/2000000000) (452443689/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (41789667/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (484106337/10000000000) := imul_nn (41789667/1250000000) (484106337/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2728148401/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (482711393/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (142607401/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (503846717/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp174 rp175 h1 h2
  have hx11r : (16832025867401587963/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16864397453597216679/512000000000000000) := imul_nn (16832025867401587963/512000000000000000) (16864397453597216679/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1529965/1048576) (1596307/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3053/2048) (33171/1048576) (by norm_num) hx11
  have hc11r : (484151367/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115210973/10000000000) := cos_encl2 _ (3053/2048) (isub (484151367/10000000000) (1115210973/10000000000) (imul_nn (799481053/10000000000) (799881287/10000000000) pt153.1 hd11.1 (by norm_num)) (imul_px (-157664843/5000000000) (157664843/5000000000) pt153.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (993766683/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9993261873/10000000000) := sin_encl2 _ (3053/2048) (iadd (993766683/1000000000) (9993261873/10000000000) (imul_nn (498148527/500000000) (9967958163/10000000000) pt153.2 hd11.1 (by norm_num)) (imul_px (-2530371/1000000000) (2530371/1000000000) pt153.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (484151367/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1115210973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (993766683/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9993261873/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (25090359/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (30000273/1250000000) := imul_nn (25090359/2500000000) (30000273/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (1030006921/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (43012573/200000000) := imul_nn (1030006921/5000000000) (43012573/200000000) hp11 hs11 (by norm_num)
  have hS11 : (2828509837/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (256355833/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2773050847/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2083007759/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-36851151/250000000) (-30384383/312500000) hM hS11 (by norm_num)
  have e2 := imul_nn (3801841879/1000000000) (5722575613/1000000000) hT hI11 (by norm_num)
  have e3 := icmul (275993949/2500000000) (330003003/1250000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (18824174273/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (29446739949/5000000000) := iadd (18824174273/5000000000) (29446739949/5000000000) (iadd (146177491/40000000) (28126727937/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2423672461/625000000) (28171102711/5000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-1497161827/10000000000) (-238309057/2500000000) hM hI11 (by norm_num)
  have f3 := icmul (11330076131/5000000000) (473138303/200000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (8037540227/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (35179214987/10000000000) := isub (8037540227/5000000000) (35179214987/10000000000) (isub (9932998901/2500000000) (57839367249/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-17250157/2000000000) (-34499243/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (3530338663/1250000000) (7385435203/2500000000) hT hi11 (by norm_num)
  have hY := iadd (28156458519/10000000000) (29507241569/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1375951367/10000000000) (3296748751/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-193220543/2500000000) (-354064879/5000000000) hM hi11 (by norm_num)
  have hYI := isub (16672649/80000000) (4069630923/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1179199219/5000000000) (-2202148437/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-377845100403/2000000000) (-940916218757/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2409954071/625000000) (42926025391/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-2833864041/625000000) (-9443170287/5000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (7943261991/10000000000) (2307948501/2500000000) hwi hi11 (by norm_num)
  have hZ := iadd (-7479712533/2000000000) (-965454657/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (193493161/5000000000) (206046797/2000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-81260449819/2000000000) (-4845751087/125000000) hw hi11 (by norm_num)
  have hZI := isub (194023536641/5000000000) (10183312077/250000000) g3 g4 (by norm_num)
  have hPR2 : (5652851329/2500000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (8948422027/2000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16980015547/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (3722302657/1000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5652851329/2500000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (16980015547/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (41/64) (21/32) (7033/512) (3610589/16777216) (5652851329/2500000000) (16980015547/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

end RB2_H_c20
end EM

#print axioms EM.RB2_H_c20.tile0
#print axioms EM.RB2_H_c20.tile1
#print axioms EM.RB2_H_c20.tile2
#print axioms EM.RB2_H_c20.tile3
#print axioms EM.RB2_H_c20.tile4
#print axioms EM.RB2_H_c20.tile5
#print axioms EM.RB2_H_c20.tile6
#print axioms EM.RB2_H_c20.tile7
#print axioms EM.RB2_H_c20.tile8
#print axioms EM.RB2_H_c20.tile9
