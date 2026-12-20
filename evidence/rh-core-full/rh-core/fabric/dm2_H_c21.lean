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
namespace RB2_H_c21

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

theorem pt0 : ((-1995193219/2000000000) ≤ Real.cos (411/128) ∧ Real.cos (411/128) ≤ (-4987983047/5000000000)) ∧ ((-692892833/10000000000) ≤ Real.sin (411/128) ∧ Real.sin (411/128) ≤ (-21652901/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 22 32 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 21 32 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1974005903/2500000000) ≤ Real.cos (5081/2048) ∧ Real.cos (5081/2048) ≤ (-7896023611/10000000000)) ∧ ((6136188647/10000000000) ≤ Real.sin (5081/2048) ∧ Real.sin (5081/2048) ≤ (767023581/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 22 32 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 21 32 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1980935659/2000000000) ≤ Real.cos (283/2048) ∧ Real.cos (283/2048) ≤ (1238084787/1250000000)) ∧ ((1377442509/10000000000) ≤ Real.sin (283/2048) ∧ Real.sin (283/2048) ≤ (137744251/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 22 32 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 21 32 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1997218791/2000000000) ≤ Real.cos (3271/1024) ∧ Real.cos (3271/1024) ≤ (-4993046977/5000000000)) ∧ ((-527188333/10000000000) ≤ Real.sin (3271/1024) ∧ Real.sin (3271/1024) ≤ (-131797083/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 22 32 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5834733/16777216) :=
  rpow_hi 5 (by norm_num) (21/32) 21 32 (5834733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((32430541/39062500) ≤ Real.cos (11657/2048) ∧ Real.cos (11657/2048) ≤ (8302218497/10000000000)) ∧ ((-2787165587/5000000000) ≤ Real.sin (11657/2048) ∧ Real.sin (11657/2048) ≤ (-5574331173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 22 32 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1294191/4194304) :=
  rpow_hi 6 (by norm_num) (21/32) 21 32 (1294191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((126887447/2500000000) ≤ Real.cos (3113/2048) ∧ Real.cos (3113/2048) ≤ (507549789/10000000000)) ∧ ((4993555677/5000000000) ≤ Real.sin (3113/2048) ∧ Real.sin (3113/2048) ≤ (1997422271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 22 32 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (4678693/16777216) :=
  rpow_hi 7 (by norm_num) (21/32) 21 32 (4678693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4892715741/5000000000) ≤ Real.cos (6859/2048) ∧ Real.cos (6859/2048) ≤ (-9785431481/10000000000)) ∧ ((-2060420037/10000000000) ≤ Real.sin (6859/2048) ∧ Real.sin (6859/2048) ≤ (-515105009/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 22 32 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2143075/8388608) :=
  rpow_hi 8 (by norm_num) (21/32) 21 32 (2143075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((98777511/400000000) ≤ Real.cos (5081/1024) ∧ Real.cos (5081/1024) ≤ (154339861/625000000)) ∧ ((-9690298091/10000000000) ≤ Real.sin (5081/1024) ∧ Real.sin (5081/1024) ≤ (-969029809/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 22 32 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (991833/4194304) :=
  rpow_hi 9 (by norm_num) (21/32) 21 32 (991833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((4962793333/5000000000) ≤ Real.cos (125/1024) ∧ Real.cos (125/1024) ≤ (9925586667/10000000000)) ∧ ((1217673733/10000000000) ≤ Real.sin (125/1024) ∧ Real.sin (125/1024) ≤ (608836867/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 22 32 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (231393/1048576) :=
  rpow_hi 10 (by norm_num) (21/32) 21 32 (231393/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((712872247/5000000000) ≤ Real.cos (731/512) ∧ Real.cos (731/512) ≤ (285148899/2000000000)) ∧ ((4948920403/5000000000) ≤ Real.sin (731/512) ∧ Real.sin (731/512) ≤ (9897840807/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 22 32 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3477813/16777216) :=
  rpow_hi 11 (by norm_num) (21/32) 21 32 (3477813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-2490455171/2500000000) ≤ Real.cos (6613/2048) ∧ Real.cos (6613/2048) ≤ (-9961820683/10000000000)) ∧ ((-87299981/1000000000) ≤ Real.sin (6613/2048) ∧ Real.sin (6613/2048) ≤ (-872999809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((-1614476137/2000000000) ≤ Real.cos (5141/2048) ∧ Real.cos (5141/2048) ≤ (-2018095171/2500000000)) ∧ ((5902259743/10000000000) ≤ Real.sin (5141/2048) ∧ Real.sin (5141/2048) ≤ (184445617/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((1230950657/1250000000) ≤ Real.cos (179/1024) ∧ Real.cos (179/1024) ≤ (9847605257/10000000000)) ∧ ((54348689/312500000) ≤ Real.sin (179/1024) ∧ Real.sin (179/1024) ≤ (1739158049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((-9954696433/10000000000) ≤ Real.cos (6629/2048) ∧ Real.cos (6629/2048) ≤ (-622168527/625000000)) ∧ ((-9507991/100000000) ≤ Real.sin (6629/2048) ∧ Real.sin (6629/2048) ≤ (-950799099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((171136561/200000000) ≤ Real.cos (5877/1024) ∧ Real.cos (5877/1024) ≤ (8556828051/10000000000)) ∧ ((-64687583/125000000) ≤ Real.sin (5877/1024) ∧ Real.sin (5877/1024) ≤ (-5175006639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((-4927357/10000000000) ≤ Real.cos (1609/1024) ∧ Real.cos (1609/1024) ≤ (-1231839/2500000000)) ∧ ((4999999393/5000000000) ≤ Real.sin (1609/1024) ∧ Real.sin (1609/1024) ≤ (9999998787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((-9658179309/10000000000) ≤ Real.cos (6971/2048) ∧ Real.cos (6971/2048) ≤ (-2414544827/2500000000)) ∧ ((-1296106907/5000000000) ≤ Real.sin (6971/2048) ∧ Real.sin (6971/2048) ≤ (-2592213813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt37 : ((1514006381/5000000000) ≤ Real.cos (10281/2048) ∧ Real.cos (10281/2048) ≤ (3028012763/10000000000)) ∧ ((-595658573/625000000) ≤ Real.sin (10281/2048) ∧ Real.sin (10281/2048) ≤ (-9530537167/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt38 : ((4916858849/5000000000) ≤ Real.cos (187/1024) ∧ Real.cos (187/1024) ≤ (9833717699/10000000000)) ∧ ((1816038607/10000000000) ≤ Real.sin (187/1024) ∧ Real.sin (187/1024) ≤ (113502413/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt39 : ((399940643/5000000000) ≤ Real.cos (3053/2048) ∧ Real.cos (3053/2048) ≤ (799881287/10000000000)) ∧ ((4983979081/5000000000) ≤ Real.sin (3053/2048) ∧ Real.sin (3053/2048) ≤ (9967958163/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt40 : ((-8973704493/10000000000) ≤ Real.cos (2749/1024) ∧ Real.cos (2749/1024) ≤ (-2243426123/2500000000)) ∧ ((110319501/250000000) ≤ Real.sin (2749/1024) ∧ Real.sin (2749/1024) ≤ (4412780041/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp41 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (11/16) 22 32 (1519681/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp42 : (((12:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3284789/16777216) :=
  rpow_hi 12 (by norm_num) (21/32) 21 32 (3284789/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt43 : ((-9944423873/10000000000) ≤ Real.cos (3325/1024) ∧ Real.cos (3325/1024) ≤ (-155381623/156250000)) ∧ ((-1052821851/10000000000) ≤ Real.sin (3325/1024) ∧ Real.sin (3325/1024) ≤ (-21056437/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp44 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (41/64) 41 64 (10761491/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp45 : (((2:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (10878681/16777216) :=
  rpow_hi 2 (by norm_num) (5/8) 40 64 (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt46 : ((-329561737/400000000) ≤ Real.cos (325/128) ∧ Real.cos (325/128) ≤ (-257470107/312500000)) ∧ ((5667288897/10000000000) ≤ Real.sin (325/128) ∧ Real.sin (325/128) ≤ (2833644449/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp47 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (41/64) 41 64 (4149865/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp48 : (((3:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (2110859/4194304) :=
  rpow_hi 3 (by norm_num) (5/8) 40 64 (2110859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt49 : ((391093081/400000000) ≤ Real.cos (433/2048) ∧ Real.cos (433/2048) ≤ (4888663513/5000000000)) ∧ ((131158841/625000000) ≤ Real.sin (433/2048) ∧ Real.sin (433/2048) ≤ (2098541457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp50 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (41/64) 41 64 (1725699/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp51 : (((4:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (7053953/16777216) :=
  rpow_hi 4 (by norm_num) (5/8) 40 64 (7053953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt52 : ((-4952668733/5000000000) ≤ Real.cos (1679/512) ∧ Real.cos (1679/512) ≤ (-1981067493/2000000000)) ∧ ((-1372694323/10000000000) ≤ Real.sin (1679/512) ∧ Real.sin (1679/512) ≤ (-686347161/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp53 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (41/64) 41 64 (2991659/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp54 : (((5:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (383481/1048576) :=
  rpow_hi 5 (by norm_num) (5/8) 40 64 (383481/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt55 : ((878991857/1000000000) ≤ Real.cos (5925/1024) ∧ Real.cos (5925/1024) ≤ (8789918571/10000000000)) ∧ ((-2384183903/5000000000) ≤ Real.sin (5925/1024) ∧ Real.sin (5925/1024) ≤ (-953673561/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp56 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (41/64) 41 64 (665467/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (((6:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1368723/4194304) :=
  rpow_hi 6 (by norm_num) (5/8) 40 64 (1368723/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt58 : ((-258695777/5000000000) ≤ Real.cos (3323/2048) ∧ Real.cos (3323/2048) ≤ (-517391553/10000000000)) ∧ ((9986606329/10000000000) ≤ Real.sin (3323/2048) ∧ Real.sin (3323/2048) ≤ (998660633/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp59 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (41/64) 41 64 (4823127/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((7:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4972031/16777216) :=
  rpow_hi 7 (by norm_num) (5/8) 40 64 (4972031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt61 : ((-4751024699/5000000000) ≤ Real.cos (7083/2048) ∧ Real.cos (7083/2048) ≤ (-9502049397/10000000000)) ∧ ((-311625693/1000000000) ≤ Real.sin (7083/2048) ∧ Real.sin (7083/2048) ≤ (-3116256929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp62 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (41/64) 41 64 (2213847/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (((8:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (4573923/16777216) :=
  rpow_hi 8 (by norm_num) (5/8) 40 64 (4573923/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt64 : ((3576367311/10000000000) ≤ Real.cos (325/64) ∧ Real.cos (325/64) ≤ (223522957/625000000)) ∧ ((-1867721573/2000000000) ≤ Real.sin (325/64) ∧ Real.sin (325/64) ≤ (-1167325983/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp65 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (41/64) 41 64 (4105897/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((9:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (132791/524288) :=
  rpow_hi 9 (by norm_num) (5/8) 40 64 (132791/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt67 : ((606539579/625000000) ≤ Real.cos (499/2048) ∧ Real.cos (499/2048) ≤ (1940926653/2000000000)) ∧ ((603121733/2500000000) ≤ Real.sin (499/2048) ∧ Real.sin (499/2048) ≤ (2412486933/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp68 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (41/64) 41 64 (959477/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (((10:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3978507/16777216) :=
  rpow_hi 10 (by norm_num) (5/8) 40 64 (3978507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt70 : ((8298173/500000000) ≤ Real.cos (3183/2048) ∧ Real.cos (3183/2048) ≤ (165963461/10000000000)) ∧ ((9998622711/10000000000) ≤ Real.sin (3183/2048) ∧ Real.sin (3183/2048) ≤ (1249827839/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp71 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (41/64) 41 64 (451323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((11:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3748433/16777216) :=
  rpow_hi 11 (by norm_num) (5/8) 40 64 (3748433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt73 : ((-1155610783/1250000000) ≤ Real.cos (5633/2048) ∧ Real.cos (5633/2048) ≤ (-9244886263/10000000000)) ∧ ((381209627/1000000000) ≤ Real.sin (5633/2048) ∧ Real.sin (5633/2048) ≤ (3812096271/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp74 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (41/64) 41 64 (1707415/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (((12:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (3550029/16777216) :=
  rpow_hi 12 (by norm_num) (5/8) 40 64 (3550029/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt76 : ((-3793498537/5000000000) ≤ Real.cos (7887/2048) ∧ Real.cos (7887/2048) ≤ (-7586997073/10000000000)) ∧ ((-6514405223/10000000000) ≤ Real.sin (7887/2048) ∧ Real.sin (7887/2048) ≤ (-3257202611/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp77 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (41/64) 41 64 (811035/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((13:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (1688401/8388608) :=
  rpow_hi 13 (by norm_num) (5/8) 40 64 (1688401/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (21/32) 42 64 (10645569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((2:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1345187/2097152) :=
  rpow_hi 2 (by norm_num) (41/64) 41 64 (1345187/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (21/32) 42 64 (4079237/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((3:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (8299735/16777216) :=
  rpow_hi 3 (by norm_num) (41/64) 41 64 (8299735/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (21/32) 42 64 (1688721/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((4:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (6902801/16777216) :=
  rpow_hi 4 (by norm_num) (41/64) 41 64 (6902801/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (21/32) 42 64 (729341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((5:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5983323/16777216) :=
  rpow_hi 5 (by norm_num) (41/64) 41 64 (5983323/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (21/32) 42 64 (5176759/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((6:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (5323741/16777216) :=
  rpow_hi 6 (by norm_num) (41/64) 41 64 (5323741/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (21/32) 42 64 (146209/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((7:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (1205783/4194304) :=
  rpow_hi 7 (by norm_num) (41/64) 41 64 (1205783/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (21/32) 42 64 (4286145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((8:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (4427699/16777216) :=
  rpow_hi 8 (by norm_num) (41/64) 41 64 (4427699/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (21/32) 42 64 (3967327/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (((9:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (2052951/8388608) :=
  rpow_hi 9 (by norm_num) (41/64) 41 64 (2052951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (21/32) 42 64 (3702283/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((10:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3837913/16777216) :=
  rpow_hi 10 (by norm_num) (41/64) 41 64 (3837913/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (21/32) 42 64 (217363/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((11:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3610589/16777216) :=
  rpow_hi 11 (by norm_num) (41/64) 41 64 (3610589/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (21/32) 42 64 (205299/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((12:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3414835/16777216) :=
  rpow_hi 12 (by norm_num) (41/64) 41 64 (3414835/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt101 : ((-9923178447/10000000000) ≤ Real.cos (209/64) ∧ Real.cos (209/64) ≤ (-4961589223/5000000000)) ∧ ((-309286429/2500000000) ≤ Real.sin (209/64) ∧ Real.sin (209/64) ≤ (-247429143/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt102 : ((-8398868767/10000000000) ≤ Real.cos (5259/2048) ∧ Real.cos (5259/2048) ≤ (-4199434383/5000000000)) ∧ ((2713807447/5000000000) ≤ Real.sin (5259/2048) ∧ Real.sin (5259/2048) ≤ (1085522979/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt103 : ((4846968921/5000000000) ≤ Real.cos (127/512) ∧ Real.cos (127/512) ≤ (9693937843/10000000000)) ∧ ((1227555407/5000000000) ≤ Real.sin (127/512) ∧ Real.sin (127/512) ≤ (491022163/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt104 : ((-9838106111/10000000000) ≤ Real.cos (6803/2048) ∧ Real.cos (6803/2048) ≤ (-983810611/1000000000)) ∧ ((-1792112767/10000000000) ≤ Real.sin (6803/2048) ∧ Real.sin (6803/2048) ≤ (-896056383/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt105 : ((9005822403/10000000000) ≤ Real.cos (11947/2048) ∧ Real.cos (11947/2048) ≤ (2251455601/2500000000)) ∧ ((-4346856663/10000000000) ≤ Real.sin (11947/2048) ∧ Real.sin (11947/2048) ≤ (-2173428331/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt106 : ((-1028496051/10000000000) ≤ Real.cos (857/512) ∧ Real.cos (857/512) ≤ (-20569921/200000000)) ∧ ((497348459/500000000) ≤ Real.sin (857/512) ∧ Real.sin (857/512) ≤ (9946969181/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt107 : ((-372700343/400000000) ≤ Real.cos (7195/2048) ∧ Real.cos (7195/2048) ≤ (-4658754287/5000000000)) ∧ ((-907745627/2500000000) ≤ Real.sin (7195/2048) ∧ Real.sin (7195/2048) ≤ (-3630982507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt108 : ((256762457/625000000) ≤ Real.cos (5259/1024) ∧ Real.cos (5259/1024) ≤ (4108199313/10000000000)) ∧ ((-9117165043/10000000000) ≤ Real.sin (5259/1024) ∧ Real.sin (5259/1024) ≤ (-4558582521/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt109 : ((4770435579/5000000000) ≤ Real.cos (623/2048) ∧ Real.cos (623/2048) ≤ (9540871159/10000000000)) ∧ ((1497646281/5000000000) ≤ Real.sin (623/2048) ∧ Real.sin (623/2048) ≤ (2995292563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt110 : ((-9274907/200000000) ≤ Real.cos (207/128) ∧ Real.cos (207/128) ≤ (-463745349/10000000000)) ∧ ((1248655153/1250000000) ≤ Real.sin (207/128) ∧ Real.sin (207/128) ≤ (399569649/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt111 : ((-473717539/500000000) ≤ Real.cos (5767/2048) ∧ Real.cos (5767/2048) ≤ (-9474350779/10000000000)) ∧ ((3199480787/10000000000) ≤ Real.sin (5767/2048) ∧ Real.sin (5767/2048) ≤ (799870197/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt112 : ((-3565576291/5000000000) ≤ Real.cos (8025/2048) ∧ Real.cos (8025/2048) ≤ (-7131152581/10000000000)) ∧ ((-1752617023/2500000000) ≤ Real.sin (8025/2048) ∧ Real.sin (8025/2048) ≤ (-7010468091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt113 : ((1125590007/5000000000) ≤ Real.cos (2529/512) ∧ Real.cos (2529/512) ≤ (450236003/2000000000)) ∧ ((-974331507/1000000000) ≤ Real.sin (2529/512) ∧ Real.sin (2529/512) ≤ (-9743315069/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp114 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (41/64) 41 64 (1546861/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((14:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (805991/4194304) :=
  rpow_hi 14 (by norm_num) (5/8) 40 64 (805991/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt116 : ((9235586007/10000000000) ≤ Real.cos (6031/1024) ∧ Real.cos (6031/1024) ≤ (1154448251/1250000000)) ∧ ((-958643283/2500000000) ≤ Real.sin (6031/1024) ∧ Real.sin (6031/1024) ≤ (-3834573131/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp117 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-((41/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (41/64) 41 64 (1479981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((15:ℕ)):ℝ)^(-((5/8):ℝ)) ≤ (771975/4194304) :=
  rpow_hi 15 (by norm_num) (5/8) 40 64 (771975/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-((21/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (21/32) 42 64 (1558347/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((13:ℕ)):ℝ)^(-((41/64):ℝ)) ≤ (3244145/16777216) :=
  rpow_hi 13 (by norm_num) (41/64) 41 64 (3244145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (43/64) 43 64 (10530895/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((2:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5322787/8388608) :=
  rpow_hi 2 (by norm_num) (21/32) 42 64 (5322787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (43/64) 43 64 (4009811/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((3:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (8158479/16777216) :=
  rpow_hi 3 (by norm_num) (21/32) 42 64 (8158479/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (43/64) 43 64 (1652535/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((4:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (6754889/16777216) :=
  rpow_hi 4 (by norm_num) (21/32) 42 64 (6754889/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (43/64) 43 64 (5689829/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((5:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (5834733/16777216) :=
  rpow_hi 5 (by norm_num) (21/32) 42 64 (5834733/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (43/64) 43 64 (5033839/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((6:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (1294191/4194304) :=
  rpow_hi 6 (by norm_num) (21/32) 42 64 (1294191/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (43/64) 43 64 (2269287/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((7:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (4678693/16777216) :=
  rpow_hi 7 (by norm_num) (21/32) 42 64 (4678693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (43/64) 43 64 (4149121/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((8:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (2143075/8388608) :=
  rpow_hi 8 (by norm_num) (21/32) 42 64 (2143075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (43/64) 43 64 (3833433/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((9:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (991833/4194304) :=
  rpow_hi 9 (by norm_num) (21/32) 42 64 (991833/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (43/64) 43 64 (1785725/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((10:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (231393/1048576) :=
  rpow_hi 10 (by norm_num) (21/32) 42 64 (231393/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (43/64) 43 64 (837479/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((11:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3477813/16777216) :=
  rpow_hi 11 (by norm_num) (21/32) 42 64 (3477813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (11/16) 44 64 (651091/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((2:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2632725/4194304) :=
  rpow_hi 2 (by norm_num) (43/64) 43 64 (2632725/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (11/16) 44 64 (3941567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((3:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (8019627/16777216) :=
  rpow_hi 3 (by norm_num) (43/64) 43 64 (8019627/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (11/16) 44 64 (6468499/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((4:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (6610145/16777216) :=
  rpow_hi 4 (by norm_num) (43/64) 43 64 (6610145/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (11/16) 44 64 (5548529/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((5:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2844917/8388608) :=
  rpow_hi 5 (by norm_num) (43/64) 43 64 (2844917/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (11/16) 44 64 (4894865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((6:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (1258461/4194304) :=
  rpow_hi 6 (by norm_num) (43/64) 43 64 (1258461/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (11/16) 44 64 (137583/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((7:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (4538579/16777216) :=
  rpow_hi 7 (by norm_num) (43/64) 43 64 (4538579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (11/16) 44 64 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((8:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (2074563/8388608) :=
  rpow_hi 8 (by norm_num) (43/64) 43 64 (2074563/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (11/16) 44 64 (3704059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((9:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (1916719/8388608) :=
  rpow_hi 9 (by norm_num) (43/64) 43 64 (1916719/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (11/16) 44 64 (3445241/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((10:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (3571455/16777216) :=
  rpow_hi 10 (by norm_num) (43/64) 43 64 (3571455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-((43/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (43/64) 43 64 (3159691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((12:ℕ)):ℝ)^(-((21/32):ℝ)) ≤ (3284789/16777216) :=
  rpow_hi 12 (by norm_num) (21/32) 42 64 (3284789/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-((11/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (11/16) 44 64 (1613363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((11:ℕ)):ℝ)^(-((43/64):ℝ)) ≤ (3349921/16777216) :=
  rpow_hi 11 (by norm_num) (43/64) 43 64 (3349921/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (14039/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (14039/1024) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4865546633946774263/512000000000000000) := imul_nn (1214047286749113021/128000000000000000) (4865546633946774263/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3357077/1048576) (3376747/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (411/128) (9835/1048576) (by norm_num) hx2
  have hc2r : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246128547/1250000000) := cos_encl2 _ (411/128) (isub (-1996493001/2000000000) (-1246128547/1250000000) (imul_py (-1995193219/2000000000) (-4987763643/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-649891/1000000000) (649891/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-149823477/2500000000) := sin_encl2 _ (411/128) (iadd (-786461279/10000000000) (-149823477/2500000000) (imul_py (-692892833/10000000000) (-346431177/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-46784223/5000000000) (46784223/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1246128547/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-149823477/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6334130163/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6190056471/10000000000) := imul_px (-6334130163/10000000000) (-6190056471/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-24951493/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-14884753/400000000) := imul_px (-24951493/500000000) (-14884753/400000000) hp2 hs2 (by norm_num)
  have hS2 : (3665869837/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3809943529/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-24951493/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-14884753/400000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15423417920624076961/1024000000000000000) := imul_nn (1924219423600562267/128000000000000000) (15423417920624076961/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2586155/1048576) (2616789/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5081/2048) (15317/1048576) (by norm_num) hx3
  have hc3r : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1951386813/2500000000) := cos_encl2 _ (5081/2048) (isub (-1996414389/2500000000) (-1951386813/2500000000) (imul_py (-1974005903/2500000000) (-1973795299/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-11204243/1250000000) (11204243/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6251529257/10000000000) := sin_encl2 _ (5081/2048) (iadd (6020193377/10000000000) (6251529257/10000000000) (imul_nn (3067766993/5000000000) (767023581/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-115340609/10000000000) (115340609/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1951386813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6251529257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-970822863/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3667603429/10000000000) := imul_px (-970822863/2500000000) (-3667603429/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2828716701/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (3040013919/10000000000) := imul_nn (2828716701/10000000000) (3040013919/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-43484323/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (1423401/100000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2329686841/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1333947547/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (973109326788731521/51200000000000000) := imul_nn (2428094573499854937/128000000000000000) (973109326788731521/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31425/262144) (41023/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (283/2048) (4799/262144) (by norm_num) hx4
  have hc4r : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (620618423/625000000) := cos_encl2 _ (283/2048) (isub (9877802113/10000000000) (620618423/625000000) (imul_nn (1980603717/2000000000) (1238084787/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3152059/1250000000) (3152059/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1558764803/10000000000) := sin_encl2 _ (283/2048) (iadd (5979447/50000000) (1558764803/10000000000) (imul_nn (1377211693/10000000000) (137744251/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-181322293/10000000000) (181322293/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (620618423/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1558764803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (190420607/500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (124937551/312500000) := imul_nn (190420607/500000000) (124937551/312500000) hp4 hc4 (by norm_num)
  have hi4 : (461078249/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (627594187/10000000000) := imul_nn (461078249/10000000000) (627594187/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (143639621/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1035085433/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (279076509/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3295489281/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2259489885267482461/102400000000000000) := imul_nn (5637861007253384001/256000000000000000) (2259489885267482461/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3327019/1048576) (3371989/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3271/1024) (22485/1048576) (by norm_num) hx5
  have hc5r : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246561671/1250000000) := cos_encl2 _ (3271/1024) (isub (-1249674831/1250000000) (-1246561671/1250000000) (imul_py (-1997218791/2000000000) (-9983798061/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-11304693/10000000000) (11304693/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889557/156250000) := sin_encl2 _ (3271/1024) (iadd (-741323811/10000000000) (-4889557/156250000) (imul_py (-527188333/10000000000) (-263533563/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-107067739/5000000000) (107067739/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1246561671/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4889557/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-869216797/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3298084059/10000000000) := imul_px (-869216797/2500000000) (-3298084059/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-257815511/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-323413/31250000) := imul_px (-257815511/10000000000) (-323413/31250000) hp5 hs5 (by norm_num)
  have hS5 : (114123337/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (842257673/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2532949579/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (3191997121/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5030902237701031771/204800000000000000) := imul_nn (6276533420702604863/256000000000000000) (5030902237701031771/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2971743/524288) (2996641/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11657/2048) (12449/524288) (by norm_num) hx6
  have hc6r : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8434578667/10000000000) := cos_encl2 _ (11657/2048) (isub (2041879477/2500000000) (8434578667/10000000000) (imul_nn (4149939039/5000000000) (8302218497/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-13236017/1000000000) (13236017/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343906759/2500000000) := sin_encl2 _ (11657/2048) (iadd (-1442865973/2500000000) (-1343906759/2500000000) (imul_py (-2787165587/5000000000) (-2786379877/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-98566359/5000000000) (98566359/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8434578667/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1343906759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1191463993/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (162660417/625000000) := imul_nn (1191463993/5000000000) (162660417/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-890419081/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-392093787/2500000000) := imul_px (-890419081/5000000000) (-392093787/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2497051323/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (688964869/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (752111417/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1623621973/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6829658145650011989/256000000000000000) := imul_nn (6816523252137489637/256000000000000000) (6829658145650011989/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1566887/1048576) (1620825/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3113/2048) (26969/1048576) (by norm_num) hx7
  have hc7r : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30576589/400000000) := cos_encl2 _ (3113/2048) (isub (250516979/10000000000) (30576589/400000000) (imul_nn (101476383/2000000000) (507549789/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-32108117/1250000000) (32108117/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000033071/2000000000) := sin_encl2 _ (3113/2048) (iadd (2492688529/2500000000) (2000033071/2000000000) (imul_nn (2495952029/2500000000) (1997422271/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-6527/5000000) (6527/5000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (30576589/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2000033071/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (65740351/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (213173737/10000000000) := imul_nn (65740351/10000000000) (213173737/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2616512801/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (348595557/1250000000) := imul_nn (2616512801/10000000000) (348595557/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1281395837/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1828999041/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1684312109/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4412386429/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29193279803655726353/1024000000000000000) := imul_nn (7284283720501190203/256000000000000000) (29193279803655726353/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482833/1048576) (3540783/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6859/2048) (28975/1048576) (by norm_num) hx8
  have hc8r : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1215595071/1250000000) := cos_encl2 _ (6859/2048) (isub (-9842366479/10000000000) (-1215595071/1250000000) (imul_py (-4892715741/5000000000) (-1956339113/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-56934997/10000000000) (56934997/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-894617689/5000000000) := sin_encl2 _ (6859/2048) (iadd (-116540903/500000000) (-894617689/5000000000) (imul_py (-2060420037/10000000000) (-2059633401/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-270398023/10000000000) (270398023/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1215595071/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-894617689/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1257236573/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2328114339/10000000000) := imul_px (-1257236573/5000000000) (-2328114339/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-297732229/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-214172087/5000000000) := imul_px (-297732229/5000000000) (-214172087/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (754977/156250000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1329883743/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (34664497/125000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (796808451/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1924219423601374963/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30846835841235701329/1024000000000000000) := imul_nn (1924219423601374963/64000000000000000) (30846835841235701329/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5172311/1048576) (5233577/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5081/1024) (30633/1048576) (by norm_num) hx9
  have hc9r : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (688132307/2500000000) := cos_encl2 _ (5081/1024) (isub (2185292549/10000000000) (688132307/2500000000) (imul_nn (2468384001/10000000000) (154339861/625000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-70772863/2500000000) (70772863/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1201752633/1250000000) := sin_encl2 _ (5081/1024) (iadd (-9762440013/10000000000) (-1201752633/1250000000) (imul_py (-9690298091/10000000000) (-4843081493/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-36070961/5000000000) (36070961/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (688132307/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1201752633/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (482466967/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (650894481/10000000000) := imul_nn (482466967/10000000000) (650894481/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1154269/5000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2122575119/10000000000) := imul_px (-1154269/5000000) (-2122575119/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (106157099/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (123798639/625000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (1451943/31250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1817839/9765625) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (806595558075486433/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16162996060277967291/512000000000000000) := imul_nn (806595558075486433/25600000000000000) (16162996060277967291/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (96163/1048576) (159837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (125/1024) (31837/1048576) (by norm_num) hx10
  have hc10r : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992511567/2000000000) := cos_encl2 _ (125/1024) (isub (4942020251/5000000000) (1992511567/2000000000) (imul_nn (992101167/1000000000) (9925586667/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1155349/312500000) (1155349/312500000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519035679/10000000000) := sin_encl2 _ (125/1024) (iadd (457875263/5000000000) (1519035679/10000000000) (imul_nn (1217112471/10000000000) (608836867/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-60272389/2000000000) (60272389/2000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1992511567/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519035679/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1014855551/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (549618279/2500000000) := imul_nn (1014855551/5000000000) (549618279/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (188051537/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (335211013/10000000000) := imul_nn (188051537/10000000000) (335211013/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2560496597/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (208962567/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (652673297/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (2196678149/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (4199913570304705651/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33664051734828853257/1024000000000000000) := imul_nn (4199913570304705651/128000000000000000) (33664051734828853257/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1463701/1048576) (1530475/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (731/512) (33387/1048576) (by norm_num) hx11
  have hc11r : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (870447479/5000000000) := cos_encl2 _ (731/512) (isub (277467829/2500000000) (870447479/5000000000) (imul_nn (1425021779/10000000000) (285148899/2000000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-315150463/10000000000) (315150463/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (397729479/400000000) := sin_encl2 _ (731/512) (iadd (9847427391/10000000000) (397729479/400000000) (imul_nn (9892823559/10000000000) (9897840807/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_px (-5674521/1250000000) (5674521/1250000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (277467829/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (870447479/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9847427391/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (397729479/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (213459171/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (180438373/5000000000) := imul_nn (213459171/10000000000) (180438373/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (1893934607/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2061171461/10000000000) := imul_nn (1893934607/10000000000) (2061171461/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (346744471/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2270064043/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (79581497/312500000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (425784961/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-156066903/1000000000) (-866861177/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (17423373999/5000000000) (58374951831/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (2348050881/10000000000) (1984822103/5000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (35634129849/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (3073886743/500000000) := iadd (35634129849/10000000000) (3073886743/500000000) (iadd (4160759871/1250000000) (28754045327/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (37957683809/10000000000) (62244978711/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-365908951/2500000000) (-79581497/1000000000) hM hI11 (by norm_num)
  have f3 := icmul (20833280677/10000000000) (22672886071/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (4020153177/2500000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (21437666919/5000000000) := isub (4020153177/2500000000) (21437666919/5000000000) (isub (38753498779/10000000000) (12741722903/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-62025691/5000000000) (-6670599/1000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (25915831751/10000000000) (3532322527/1250000000) hT hi11 (by norm_num)
  have hY := iadd (25791780369/10000000000) (14095937113/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1460444289/5000000000) (4947606091/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-70852769/1000000000) (-147963641/2500000000) hM hi11 (by norm_num)
  have hYI := isub (1756371571/5000000000) (5656133781/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-121/512) (-105/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-235249196291/1250000000) (-4686145401/25000000) hm hsq (by norm_num)
  have hwi := imul_nn (10690307617/2500000000) (12853088379/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-33958385783/5000000000) (-40012028499/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (4049348711/5000000000) (5298483791/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-1869314817/312500000) (-29415060917/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (11409721/125000000) (371070457/2000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-77582228739/2000000000) (-71002023587/2000000000) hw hi11 (by norm_num)
  have hZI := isub (71184579123/2000000000) (19488324799/500000000) g3 g4 (by norm_num)
  have hPR2 : (21085025507/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (24179501653/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (15948931389/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (344310459/78125000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21085025507/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (15948931389/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (21/32) (11/16) (14039/1024) (3477813/16777216) (21085025507/10000000000) (15948931389/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (14039/1024) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14039/1024) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4865546633933998773/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (4865546633933998773/512000000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3376241/1048576) (3395471/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6613/2048) (9615/1048576) (by norm_num) hx2
  have hc2r : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953396841/10000000000) := cos_encl2 _ (6613/2048) (isub (-398793029/400000000) (-9953396841/10000000000) (imul_py (-2490455171/2500000000) (-4980700941/5000000000) pt30.1 hd2.1 (by norm_num)) (imul_nx (-8005041/10000000000) (8005041/10000000000) pt30.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-781617409/10000000000) := sin_encl2 _ (6613/2048) (iadd (-241086377/2500000000) (-781617409/10000000000) (imul_py (-87299981/1000000000) (-872963107/10000000000) pt30.2 hd2.1 (by norm_num)) (imul_nx (-45672849/5000000000) (45672849/5000000000) pt30.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953396841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-781617409/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-790763777/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6180350401/10000000000) := imul_px (-790763777/1250000000) (-6180350401/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-611901967/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-485328731/10000000000) := imul_px (-611901967/10000000000) (-485328731/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (459236223/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3819649599/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-611901967/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-485328731/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7711708960299255971/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (7711708960299255971/512000000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2616783/1048576) (2647601/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5141/2048) (15409/1048576) (by norm_num) hx3
  have hc3r : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399238719/500000000) := cos_encl2 _ (5141/2048) (isub (-8159115381/10000000000) (-399238719/500000000) (imul_py (-1614476137/2000000000) (-2017877269/2500000000) pt31.1 hd3.1 (by norm_num)) (imul_px (-10841837/1250000000) (10841837/1250000000) pt31.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6020884731/10000000000) := sin_encl2 _ (5141/2048) (iadd (1156599493/2000000000) (6020884731/10000000000) (imul_nn (1475405613/2500000000) (184445617/312500000) pt31.2 hd3.1 (by norm_num)) (imul_nx (-118624987/10000000000) (118624987/10000000000) pt31.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-399238719/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6020884731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1983820543/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-375181713/1000000000) := imul_px (-1983820543/5000000000) (-375181713/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (21738121/80000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2927855351/10000000000) := imul_nn (21738121/80000000) (2927855351/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-146875651/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (67832469/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1052681579/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (122126331/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9731093267874525681/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (9731093267874525681/512000000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (41021/262144) (50627/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (179/1024) (4803/262144) (by norm_num) hx4
  have hc4r : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (617466881/625000000) := cos_encl2 _ (179/1024) (isub (9814087519/10000000000) (617466881/625000000) (imul_nn (4922976179/5000000000) (9847605257/10000000000) pt32.1 hd4.1 (by norm_num)) (imul_px (-31864839/10000000000) (31864839/10000000000) pt32.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (239948223/1250000000) := sin_encl2 _ (179/1024) (iadd (1558438399/10000000000) (239948223/1250000000) (imul_nn (869433067/5000000000) (1739158049/10000000000) pt32.2 hd4.1 (by norm_num)) (imul_px (-36085547/2000000000) (36085547/2000000000) pt32.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (617466881/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (239948223/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3783846813/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3977699511/10000000000) := imul_nn (3783846813/10000000000) (3977699511/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (600859953/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (386434463/5000000000) := imul_nn (600859953/10000000000) (386434463/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3490095511/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (202276599/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2706223111/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1607697773/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22594898852649231513/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (22594898852649231513/1024000000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3371609/1048576) (3416487/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6629/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1241508811/1250000000) := cos_encl2 _ (6629/2048) (isub (-9975043057/10000000000) (-1241508811/1250000000) (imul_py (-9954696433/10000000000) (-1244052139/1250000000) pt33.1 hd5.1 (by norm_num)) (imul_nx (-79479/39062500) (79479/39062500) pt33.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-46097243/625000000) := sin_encl2 _ (6629/2048) (iadd (-1163824607/10000000000) (-46097243/625000000) (imul_py (-9507991/100000000) (-190116279/2000000000) pt33.2 hd5.1 (by norm_num)) (imul_nx (-213025507/10000000000) (213025507/10000000000) pt33.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1241508811/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-46097243/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3469092423/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3284715481/10000000000) := imul_px (-3469092423/10000000000) (-3284715481/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-404751649/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-243923081/10000000000) := imul_px (-404751649/10000000000) (-243923081/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1312693/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (760816499/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1150735731/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (594294493/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25154511188479551719/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (25154511188479551719/1024000000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5993025/1048576) (6043071/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5877/1024) (25023/1048576) (by norm_num) hx6
  have hc6r : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1085040417/1250000000) := cos_encl2 _ (5877/1024) (isub (8430896291/10000000000) (1085040417/1250000000) (imul_nn (1069298947/1250000000) (8556828051/10000000000) pt34.1 hd6.1 (by norm_num)) (imul_nx (-24699057/2000000000) (24699057/2000000000) pt34.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4969334737/10000000000) := sin_encl2 _ (5877/1024) (iadd (-5379205009/10000000000) (-4969334737/10000000000) (imul_py (-64687583/125000000) (-2586766553/5000000000) pt34.2 hd6.1 (by norm_num)) (imul_px (-204198369/10000000000) (204198369/10000000000) pt34.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1085040417/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4969334737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2459770391/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (535678689/2000000000) := imul_nn (2459770391/10000000000) (535678689/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1659803083/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-362459163/2500000000) := imul_px (-1659803083/10000000000) (-362459163/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2480773479/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (429901243/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (641668379/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1521635813/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27318632582574426781/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (27318632582574426781/1024000000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1620687/1048576) (1674545/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1609/1024) (26929/1048576) (by norm_num) hx7
  have hc7r : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (50377839/2000000000) := cos_encl2 _ (1609/1024) (isub (-261742283/10000000000) (50377839/2000000000) (imul_py (-4927357/10000000000) (-4925731/10000000000) pt35.1 hd7.1 (by norm_num)) (imul_px (-128407463/5000000000) (128407463/5000000000) pt35.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000125329/10000000000) := sin_encl2 _ (1609/1024) (iadd (2499143637/2500000000) (10000125329/10000000000) (imul_nn (999670109/1000000000) (9999998787/10000000000) pt35.2 hd7.1 (by norm_num)) (imul_nx (-63271/5000000000) (63271/5000000000) pt35.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (50377839/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10000125329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-72992551/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (35122401/5000000000) := imul_px (-72992551/10000000000) (35122401/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1311644283/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1394376647/5000000000) := imul_nn (1311644283/5000000000) (1394376647/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (37621577/156250000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1754727373/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (652991389/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4310389107/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29193279803630091139/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (29193279803630091139/1024000000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1770163/524288) (1798989/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6971/2048) (14413/524288) (by norm_num) hx8
  have hc8r : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1916653649/2000000000) := cos_encl2 _ (6971/2048) (isub (-304045027/312500000) (-1916653649/2000000000) (imul_py (-9658179309/10000000000) (-48272649/50000000) pt36.1 hd8.1 (by norm_num)) (imul_nx (-14252311/2000000000) (14252311/2000000000) pt36.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1162862501/5000000000) := sin_encl2 _ (6971/2048) (iadd (-357215389/1250000000) (-1162862501/5000000000) (imul_py (-1296106907/5000000000) (-25912343/100000000) pt36.2 hd8.1 (by norm_num)) (imul_nx (-132754649/5000000000) (132754649/5000000000) pt36.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1916653649/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1162862501/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2485623537/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-114712049/500000000) := imul_px (-2485623537/10000000000) (-114712049/500000000) hp8 hc8 (by norm_num)
  have hi8 : (-182518809/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-278390079/5000000000) := imul_px (-182518809/2500000000) (-278390079/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-77842609/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (607606883/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2534881709/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3753608949/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7711708960302513019/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15453080452411901663/512000000000000000) := imul_nn (7711708960302513019/256000000000000000) (15453080452411901663/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5233419/1048576) (5294325/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10281/2048) (30453/1048576) (by norm_num) hx9
  have hc9r : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3304800949/10000000000) := cos_encl2 _ (10281/2048) (isub (42967931/156250000) (3304800949/10000000000) (imul_nn (302673577/1000000000) (3028012763/10000000000) pt37.1 hd9.1 (by norm_num)) (imul_nx (-138394093/5000000000) (138394093/5000000000) pt37.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1887715521/2000000000) := sin_encl2 _ (10281/2048) (iadd (-4809238727/5000000000) (-1887715521/2000000000) (imul_py (-595658573/625000000) (-9526517891/10000000000) pt37.2 hd9.1 (by norm_num)) (imul_px (-43970143/5000000000) (43970143/5000000000) pt37.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3304800949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1887715521/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (60713101/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (195372739/2500000000) := imul_nn (60713101/1000000000) (195372739/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-227449497/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1041920433/5000000000) := imul_px (-227449497/1000000000) (-1041920433/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (529288401/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (998352361/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (260386739/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1669768083/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3232599212053027129/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8097040479516699477/256000000000000000) := imul_nn (3232599212053027129/102400000000000000) (8097040479516699477/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159477/1048576) (223499/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (187/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9889157851/10000000000) := cos_encl2 _ (187/1024) (isub (1954739043/2000000000) (9889157851/10000000000) (imul_nn (9829135367/10000000000) (9833717699/10000000000) pt38.1 hd10.1 (by norm_num)) (imul_px (-6930019/1250000000) (6930019/1250000000) pt38.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (264530377/1250000000) := sin_encl2 _ (187/1024) (iadd (757493979/5000000000) (264530377/1250000000) (imul_nn (907596183/5000000000) (113502413/625000000) pt38.2 hd10.1 (by norm_num)) (imul_px (-37525551/1250000000) (37525551/1250000000) pt38.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9889157851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (264530377/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (501762859/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (13639223/62500000) := imul_nn (501762859/2500000000) (13639223/62500000) hp10 hc10 (by norm_num)
  have hi10 : (311106361/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (466998883/10000000000) := imul_nn (311106361/10000000000) (466998883/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2536339837/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2089490201/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (5714931/100000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1068383483/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16832025867401587963/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16864397453597216679/512000000000000000) := imul_nn (16832025867401587963/512000000000000000) (16864397453597216679/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1529965/1048576) (1596307/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3053/2048) (33171/1048576) (by norm_num) hx11
  have hc11r : (484151367/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1115210973/10000000000) := cos_encl2 _ (3053/2048) (isub (484151367/10000000000) (1115210973/10000000000) (imul_nn (799481053/10000000000) (799881287/10000000000) pt39.1 hd11.1 (by norm_num)) (imul_px (-157664843/5000000000) (157664843/5000000000) pt39.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (993766683/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9993261873/10000000000) := sin_encl2 _ (3053/2048) (iadd (993766683/1000000000) (9993261873/10000000000) (imul_nn (498148527/500000000) (9967958163/10000000000) pt39.2 hd11.1 (by norm_num)) (imul_px (-2530371/1000000000) (2530371/1000000000) pt39.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (484151367/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (1115210973/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (993766683/1000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9993261873/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (46557897/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (23117633/1000000000) := imul_nn (46557897/5000000000) (23117633/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (382258033/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2071541313/10000000000) := imul_nn (382258033/2000000000) (2071541313/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2629455631/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1102539183/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (496556653/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4208308279/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1519681/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp41 rp42 h1 h2
  have hx12r : (34885604456360577457/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17476348467965284469/512000000000000000) := imul_nn (34885604456360577457/1024000000000000000) (17476348467965284469/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1390185/524288) (1424791/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (2749/1024) (17303/524288) (by norm_num) hx12
  have hc12r : (-4559669413/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8823183131/10000000000) := cos_encl2 _ (2749/1024) (isub (-4559669413/5000000000) (-8823183131/10000000000) (imul_py (-8973704493/10000000000) (-1121102183/1250000000) pt40.1 hd12.1 (by norm_num)) (imul_px (-145634333/10000000000) (145634333/10000000000) pt40.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (4114219011/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (941787579/2000000000) := sin_encl2 _ (2749/1024) (iadd (4114219011/10000000000) (941787579/2000000000) (imul_nn (882075373/2000000000) (4412780041/10000000000) pt40.2 hd12.1 (by norm_num)) (imul_nx (-148078927/5000000000) (148078927/5000000000) pt40.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4559669413/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-8823183131/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (4114219011/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (941787579/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-71418533/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-159840867/1000000000) := imul_px (-71418533/400000000) (-159840867/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (149066459/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (460978371/5000000000) := imul_nn (149066459/2000000000) (460978371/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (421996153/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1405874031/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (80702889/250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5130265021/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-966538397/10000000000) (-52749519/2000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (44257338229/10000000000) (70471003697/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-214255599/100000000) (-479522601/250000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (5466309983/2500000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (25513176031/5000000000) := iadd (5466309983/2500000000) (25513176031/5000000000) (iadd (5411349979/1250000000) (35103628051/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5785550773/5000000000) (7724618797/2000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-1763528601/10000000000) (-15762283/156250000) hM hI12 (by norm_num)
  have f3 := icmul (447199377/500000000) (1382935113/1250000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (758203377/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (15721317523/5000000000) := isub (758203377/5000000000) (15721317523/5000000000) (isub (6289943829/5000000000) (20193311293/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (499502709/10000000000) (306876509/5000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (10218476649/10000000000) (6332150163/5000000000) hT hi12 (by norm_num)
  have hY := iadd (5358989679/5000000000) (414939167/312500000) u1 u2 (by norm_num)
  have v1 := imul_px (-3065713761/1250000000) (-21914120427/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-316922631/10000000000) (-116458171/5000000000) hM hi12 (by norm_num)
  have hYI := isub (-12146396873/5000000000) (-5399299449/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-121/512) (-105/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1889230384827/10000000000) (-1881681070327/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (42843627929/10000000000) (51511230469/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (150384766849/5000000000) (337315156459/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (3193273953/10000000000) (2374556311/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (303962807651/10000000000) (342064269081/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-9197141283/10000000000) (-6848162633/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-174178869049/10000000000) (-7012388353/500000000) hw hi12 (by norm_num)
  have hZI := isub (131050625777/10000000000) (10458169151/625000000) g3 g4 (by norm_num)
  have hPR2 : (1733706609/1000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (48042808697/10000000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (6612539721/5000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (22375525357/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1733706609/1000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (6612539721/5000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (21/32) (11/16) (7033/512) (3284789/16777216) (1733706609/1000000000) (6612539721/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (14093/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (14093/1024) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp44 rp45 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4884261607821916781/512000000000000000) := imul_nn (2437452060435772731/256000000000000000) (4884261607821916781/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (848757/262144) (853643/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3325/1024) (2443/262144) (by norm_num) hx2
  have hc2r : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9934180469/10000000000) := cos_encl2 _ (3325/1024) (isub (-4977117721/5000000000) (-9934180469/10000000000) (imul_py (-9944423873/10000000000) (-4971996019/5000000000) pt43.1 hd2.1 (by norm_num)) (imul_nx (-9811569/10000000000) (9811569/10000000000) pt43.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-960101007/10000000000) := sin_encl2 _ (3325/1024) (iadd (-45819879/400000000) (-960101007/10000000000) (imul_py (-1052821851/10000000000) (-1052776131/10000000000) pt43.2 hd2.1 (by norm_num)) (imul_nx (-23168781/2500000000) (23168781/2500000000) pt43.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9934180469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-960101007/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1613631129/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3186064771/5000000000) := imul_px (-1613631129/2500000000) (-3186064771/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-371381527/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-615842243/10000000000) := imul_px (-371381527/5000000000) (-615842243/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (886368871/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1813935229/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-371381527/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-615842243/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15482742984212202907/1024000000000000000) := imul_nn (3863270113098131437/256000000000000000) (15482742984212202907/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323579/524288) (1338821/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (325/128) (7621/524288) (by norm_num) hx3
  have hc3r : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1019474229/1250000000) := cos_encl2 _ (325/128) (isub (-32505557/39062500) (-1019474229/1250000000) (imul_py (-329561737/400000000) (-8238172999/10000000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-82379167/10000000000) (82379167/10000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893525421/5000000000) := sin_encl2 _ (325/128) (iadd (221877129/400000000) (2893525421/5000000000) (imul_nn (5666690169/10000000000) (2833644449/5000000000) pt46.2 hd3.1 (by norm_num)) (imul_nx (-14970243/1250000000) (14970243/1250000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1019474229/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2893525421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2093952867/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2017345629/5000000000) := imul_px (-2093952867/5000000000) (-2017345629/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2744079029/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (728109381/2500000000) := imul_nn (2744079029/10000000000) (728109381/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-2569721/40000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-254263/6250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (80052639/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2296595281/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp50 rp51 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (976852321563757627/51200000000000000) := imul_nn (4874904120874815807/256000000000000000) (976852321563757627/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (202413/1048576) (240979/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (433/2048) (19283/1048576) (by norm_num) hx4
  have hc4r : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907959289/5000000000) := cos_encl2 _ (433/2048) (isub (9737082219/10000000000) (4907959289/5000000000) (imul_nn (9775673771/10000000000) (4888663513/5000000000) pt49.1 hd4.1 (by norm_num)) (imul_px (-602993/156250000) (602993/156250000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1139171793/5000000000) := sin_encl2 _ (433/2048) (iadd (1918384483/10000000000) (1139171793/5000000000) (imul_nn (524546653/2500000000) (2098541457/10000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-179802129/10000000000) (179802129/10000000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4907959289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1139171793/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1001553121/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (257942931/625000000) := imul_nn (1001553121/2500000000) (257942931/625000000) hp4 hc4 (by norm_num)
  have hi4 : (98662203/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (957925831/10000000000) := imul_nn (98662203/1250000000) (957925831/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1681891117/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (232516631/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2790613599/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (406815139/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp53 rp54 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2268180849994631407/102400000000000000) := imul_nn (11319176838142463511/512000000000000000) (2268180849994631407/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3416199/1048576) (3460985/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1679/512) (22393/1048576) (by norm_num) hx5
  have hc5r : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1974752797/2000000000) := cos_encl2 _ (1679/512) (isub (-9934652217/10000000000) (-1974752797/2000000000) (imul_py (-4952668733/5000000000) (-618942421/625000000) pt52.1 hd5.1 (by norm_num)) (imul_nx (-29314751/10000000000) (29314751/10000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534557/39062500) := sin_encl2 _ (1679/512) (iadd (-316845807/2000000000) (-4534557/39062500) (imul_py (-1372694323/10000000000) (-171547663/1250000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-26441839/1250000000) (26441839/1250000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1974752797/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534557/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3633261077/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1760657721/5000000000) := imul_px (-3633261077/10000000000) (-1760657721/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-4635023/80000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-206998417/5000000000) := imul_px (-4635023/80000000) (-206998417/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-269478843/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (99475327/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (552808931/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1420262139/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5050253239968704377/204800000000000000) := imul_nn (12601444347074341993/512000000000000000) (5050253239968704377/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6042291/1048576) (6092109/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5925/1024) (24909/1048576) (by norm_num) hx6
  have hc6r : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8903191499/10000000000) := cos_encl2 _ (5925/1024) (isub (8674165551/10000000000) (8903191499/10000000000) (imul_nn (8787438479/10000000000) (8789918571/10000000000) pt55.1 hd6.1 (by norm_num)) (imul_nx (-3539779/312500000) (3539779/312500000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2279108619/5000000000) := sin_encl2 _ (5925/1024) (iadd (-4977172969/10000000000) (-2279108619/5000000000) (imul_py (-2384183903/5000000000) (-4767022401/10000000000) pt55.2 hd6.1 (by norm_num)) (imul_px (-208805163/10000000000) (208805163/10000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8903191499/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2279108619/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (688120237/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (581073903/2000000000) := imul_nn (688120237/2500000000) (581073903/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1624195843/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1446410727/10000000000) := imul_px (-1624195843/10000000000) (-1446410727/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (496600421/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3104320169/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (587039881/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1394113551/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6855927932662270743/256000000000000000) := imul_nn (13685586078299447507/512000000000000000) (6855927932662270743/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (837227/524288) (864149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3323/2048) (13461/524288) (by norm_num) hx7
  have hc7r : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816701/10000000000) := cos_encl2 _ (3323/2048) (isub (-386897937/5000000000) (-260816701/10000000000) (imul_py (-258695777/5000000000) (-517221021/10000000000) pt58.1 hd7.1 (by norm_num)) (imul_px (-1602527/62500000) (1602527/62500000) pt58.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1999978053/2000000000) := sin_encl2 _ (3323/2048) (iadd (4985015413/5000000000) (1999978053/2000000000) (imul_nn (9983314761/10000000000) (998660633/1000000000) pt58.2 hd7.1 (by norm_num)) (imul_nx (-2656787/2000000000) (2656787/2000000000) pt58.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-260816701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1999978053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-5732979/250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-37489893/5000000000) := imul_px (-5732979/250000000) (-37489893/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1433096077/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (46305139/156250000) := imul_nn (1433096077/5000000000) (46305139/156250000) hp7 hs7 (by norm_num)
  have hS7 : (450736589/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3029340383/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (690646407/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4357642447/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp62 rp63 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29305569646906485611/1024000000000000000) := imul_nn (14624712362627710733/512000000000000000) (29305569646906485611/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (449709/131072) (456915/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7083/2048) (3603/131072) (by norm_num) hx8
  have hc8r : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1882559501/2000000000) := cos_encl2 _ (7083/2048) (isub (-9587711277/10000000000) (-1882559501/2000000000) (imul_py (-4751024699/5000000000) (-1187307423/1250000000) pt61.1 hd8.1 (by norm_num)) (imul_nx (-85661879/10000000000) (85661879/10000000000) pt61.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1426940247/5000000000) := sin_encl2 _ (7083/2048) (iadd (-3377455997/10000000000) (-1426940247/5000000000) (imul_py (-311625693/1000000000) (-3115079561/10000000000) pt61.2 hd8.1 (by norm_num)) (imul_nx (-261199067/10000000000) (261199067/10000000000) pt61.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1882559501/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1426940247/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-326733687/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2484142007/10000000000) := imul_px (-326733687/1250000000) (-2484142007/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-184157177/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-37658541/500000000) := imul_px (-184157177/2000000000) (-37658541/500000000) hp8 hs8 (by norm_num)
  have hS8 : (-360186551/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (68149797/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (50648923/200000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3604471627/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30965485968411905323/1024000000000000000) := imul_nn (3863270113099763093/128000000000000000) (30965485968411905323/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1323579/262144) (1338821/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (325/64) (7621/262144) (by norm_num) hx9
  have hc9r : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1923928763/5000000000) := cos_encl2 _ (325/64) (isub (3303365777/10000000000) (1923928763/5000000000) (imul_nn (3574855991/10000000000) (223522957/625000000) pt64.1 hd9.1 (by norm_num)) (imul_nx (-135745107/5000000000) (135745107/5000000000) pt64.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2307672511/2500000000) := sin_encl2 _ (325/64) (iadd (-9442579329/10000000000) (-2307672511/2500000000) (imul_py (-1867721573/2000000000) (-2333665377/2500000000) pt64.2 hd9.1 (by norm_num)) (imul_px (-12996433/1250000000) (12996433/1250000000) pt64.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1923928763/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2307672511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (25263577/312500000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (974580477/10000000000) := imul_nn (25263577/312500000) (974580477/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2391604523/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1129515843/5000000000) := imul_px (-2391604523/10000000000) (-1129515843/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (448247913/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1519778853/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (140841627/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1345439941/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp68 rp69 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16225165857788830617/512000000000000000) := imul_nn (1619408095902054263/51200000000000000) (16225165857788830617/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (287489/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (499/2048) (32001/1048576) (by norm_num) hx10
  have hc10r : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (391130353/400000000) := cos_encl2 _ (499/2048) (isub (9626488349/10000000000) (391130353/400000000) (imul_nn (9700113909/10000000000) (1940926653/2000000000) pt67.1 hd10.1 (by norm_num)) (imul_px (-1840639/250000000) (1840639/250000000) pt67.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (677164523/2500000000) := sin_encl2 _ (499/2048) (iadd (2115192301/10000000000) (677164523/2500000000) (imul_nn (120568173/500000000) (2412486933/10000000000) pt67.2 hd10.1 (by norm_num)) (imul_px (-296171159/10000000000) (296171159/10000000000) pt67.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (391130353/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (677164523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (550531993/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1159395909/5000000000) := imul_nn (550531993/2500000000) (1159395909/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (483865347/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (642324399/10000000000) := imul_nn (483865347/10000000000) (642324399/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (530075177/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3838570671/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (312353487/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (99388217/500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp71 rp72 h1 h2
  have hx11r : (8432198726792176661/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33793538079560013459/1024000000000000000) := imul_nn (8432198726792176661/256000000000000000) (33793538079560013459/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1596295/1048576) (1663097/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3183/2048) (33401/1048576) (by norm_num) hx11
  have hc11r : (-1220909/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (121114087/2500000000) := cos_encl2 _ (3183/2048) (isub (-1220909/80000000) (121114087/2500000000) (imul_nn (82939631/5000000000) (165963461/10000000000) pt70.1 hd11.1 (by norm_num)) (imul_px (-318492887/10000000000) (318492887/10000000000) pt70.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9988263579/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10003909259/10000000000) := sin_encl2 _ (3183/2048) (iadd (9988263579/10000000000) (10003909259/10000000000) (imul_nn (4996775063/5000000000) (1249827839/1250000000) pt70.2 hd11.1 (by norm_num)) (imul_px (-5286547/10000000000) (5286547/10000000000) pt70.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1220909/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (121114087/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9988263579/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (10003909259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-681951/200000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (6764949/625000000) := imul_px (-681951/200000000) (6764949/625000000) hp11 hc11 (by norm_num)
  have hi11 : (42991/200000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2235113597/10000000000) := imul_nn (42991/200000) (2235113597/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (523255667/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (789361971/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1387128487/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4222877937/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp74 rp75 h1 h2
  have hx12r : (17476348467952414079/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35019789415474869049/1024000000000000000) := imul_nn (17476348467952414079/512000000000000000) (35019789415474869049/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2849571/1048576) (2918621/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5633/2048) (34525/1048576) (by norm_num) hx12
  have hc12r : (-9370401843/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4557179757/5000000000) := cos_encl2 _ (5633/2048) (isub (-9370401843/10000000000) (-4557179757/5000000000) (imul_py (-1155610783/1250000000) (-9239875093/10000000000) pt73.1 hd12.1 (by norm_num)) (imul_px (-125515579/10000000000) (125515579/10000000000) pt73.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (70112729/200000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (514561219/1250000000) := sin_encl2 _ (5633/2048) (iadd (70112729/200000000) (514561219/1250000000) (imul_nn (3810029931/10000000000) (3812096271/10000000000) pt73.2 hd12.1 (by norm_num)) (imul_nx (-304393481/10000000000) (304393481/10000000000) pt73.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9370401843/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4557179757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (70112729/200000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (514561219/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-247845041/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-927567133/5000000000) := imul_px (-247845041/1250000000) (-927567133/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (713536293/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (435520947/5000000000) := imul_nn (713536293/10000000000) (435520947/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (633518007/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2091675589/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3487793267/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5093919831/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp77 rp78 h1 h2
  have hx13r : (18039288831020392767/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3614783129471802599/102400000000000000) := imul_nn (18039288831020392767/512000000000000000) (3614783129471802599/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4002473/1048576) (4073815/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (7887/2048) (35671/1048576) (by norm_num) hx13
  have hc13r : (-1952151869/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-28753893/39062500) := cos_encl2 _ (7887/2048) (isub (-1952151869/2500000000) (-28753893/39062500) (imul_py (-3793498537/5000000000) (-758260701/1000000000) pt76.1 hd13.1 (by norm_num)) (imul_nx (-110805201/5000000000) (110805201/5000000000) pt76.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-6772503609/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6252537407/10000000000) := sin_encl2 _ (7887/2048) (iadd (-6772503609/10000000000) (-6252537407/10000000000) (imul_py (-6514405223/10000000000) (-6510635793/10000000000) pt76.2 hd13.1 (by norm_num)) (imul_nx (-129049193/5000000000) (129049193/5000000000) pt76.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1952151869/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-28753893/39062500) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-6772503609/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6252537407/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-785831253/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-44480159/312500000) := imul_px (-785831253/5000000000) (-44480159/312500000) hp13 hc13 (by norm_num)
  have hi13 : (-681561343/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-604513487/5000000000) := imul_px (-681561343/5000000000) (-604513487/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-938144499/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (668310501/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2124670581/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3884892857/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-125308219/5000000000) (87951047/2500000000) hM hS13 (by norm_num)
  have e2 := imul_nn (14592586129/5000000000) (53466596713/10000000000) hT hI13 (by norm_num)
  have e3 := icmul (-10215806289/5000000000) (-578242067/312500000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (4251471621/5000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (35314654757/10000000000) := iadd (4251471621/5000000000) (35314654757/10000000000) (iadd (1446727791/500000000) (53818400901/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-12911396899/10000000000) (45988769/50000000) hT hS13 (by norm_num)
  have f2 := imul_py (-728417411/5000000000) (-76355349/1000000000) hM hI13 (by norm_num)
  have f3 := icmul (-8860297459/5000000000) (-7858675331/5000000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (3569507253/10000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (1418759177/500000000) := isub (3569507253/10000000000) (1418759177/500000000) (isub (-12147843409/10000000000) (5327294311/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (127880457/2500000000) (115112/1953125) hM hr13 (by norm_num)
  have u2 := imul_px (-18760242201/10000000000) (-8303795613/5000000000) hT hi13 (by norm_num)
  have hY := iadd (-18248720373/10000000000) (-8009108893/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4326062441/2000000000) (-1955180989/1000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (108623517/2500000000) (7987047/156250000) hM hi13 (by norm_num)
  have hYI := isub (-22141483213/10000000000) (-9993151979/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-123/512) (-115/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-948260083199/5000000000) (-944556598663/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4292602539/1250000000) (38707580567/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (53777955447/2000000000) (298068963741/10000000000) hw hr13 (by norm_num)
  have g2 := imul_px (-131907953/250000000) (-2075948903/5000000000) hwi hi13 (by norm_num)
  have hZ := iadd (52722691823/2000000000) (58783413187/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1520881327/2500000000) (-610994059/1250000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (36543821/1600000) (32314870791/1250000000) hw hi13 (by norm_num)
  have hZI := isub (-66150622909/2500000000) (-116643416861/5000000000) g3 g4 (by norm_num)
  have hPR2 : (18201882001/10000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (463230987/100000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (11866489413/10000000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (18975248363/5000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18201882001/10000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (11866489413/10000000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (5/8) (41/64) (14093/1024) (1688401/8388608) (18201882001/10000000000) (11866489413/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (14093/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (14093/1024) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4884261607821916781/512000000000000000) := imul_nn (2437452060435772731/256000000000000000) (4884261607821916781/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (848757/262144) (853643/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3325/1024) (2443/262144) (by norm_num) hx2
  have hc2r : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9934180469/10000000000) := cos_encl2 _ (3325/1024) (isub (-4977117721/5000000000) (-9934180469/10000000000) (imul_py (-9944423873/10000000000) (-4971996019/5000000000) pt43.1 hd2.1 (by norm_num)) (imul_nx (-9811569/10000000000) (9811569/10000000000) pt43.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-960101007/10000000000) := sin_encl2 _ (3325/1024) (iadd (-45819879/400000000) (-960101007/10000000000) (imul_py (-1052821851/10000000000) (-1052776131/10000000000) pt43.2 hd2.1 (by norm_num)) (imul_nx (-23168781/2500000000) (23168781/2500000000) pt43.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9934180469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-960101007/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1596249117/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-252139577/400000000) := imul_px (-1596249117/2500000000) (-252139577/400000000) hp2 hc2 (by norm_num)
  have hi2 : (-36738101/500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-121841687/2000000000) := imul_px (-36738101/500000000) (-121841687/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (903750883/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (147860423/400000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-36738101/500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-121841687/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15482742984212202907/1024000000000000000) := imul_nn (3863270113098131437/256000000000000000) (15482742984212202907/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323579/524288) (1338821/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (325/128) (7621/524288) (by norm_num) hx3
  have hc3r : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1019474229/1250000000) := cos_encl2 _ (325/128) (isub (-32505557/39062500) (-1019474229/1250000000) (imul_py (-329561737/400000000) (-8238172999/10000000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-82379167/10000000000) (82379167/10000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893525421/5000000000) := sin_encl2 _ (325/128) (iadd (221877129/400000000) (2893525421/5000000000) (imul_nn (5666690169/10000000000) (2833644449/5000000000) pt46.2 hd3.1 (by norm_num)) (imul_nx (-14970243/1250000000) (14970243/1250000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1019474229/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2893525421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2058315347/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-49575293/125000000) := imul_px (-2058315347/5000000000) (-49575293/125000000) hp3 hc3 (by norm_num)
  have hi3 : (2697376591/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2862870003/10000000000) := imul_nn (2697376591/10000000000) (2862870003/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-250813581/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-53902573/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1962614571/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (17606731/78125000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp83 rp84 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (976852321563757627/51200000000000000) := imul_nn (4874904120874815807/256000000000000000) (976852321563757627/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (202413/1048576) (240979/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (433/2048) (19283/1048576) (by norm_num) hx4
  have hc4r : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907959289/5000000000) := cos_encl2 _ (433/2048) (isub (9737082219/10000000000) (4907959289/5000000000) (imul_nn (9775673771/10000000000) (4888663513/5000000000) pt49.1 hd4.1 (by norm_num)) (imul_px (-602993/156250000) (602993/156250000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1139171793/5000000000) := sin_encl2 _ (433/2048) (iadd (1918384483/10000000000) (1139171793/5000000000) (imul_nn (524546653/2500000000) (2098541457/10000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-179802129/10000000000) (179802129/10000000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4907959289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1139171793/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3920368009/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (201932587/500000000) := imul_nn (3920368009/10000000000) (201932587/500000000) hp4 hc4 (by norm_num)
  have hi4 : (386192341/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (937399411/10000000000) := imul_nn (386192341/5000000000) (937399411/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3418740847/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (30153111/80000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2734999253/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3191060979/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2268180849994631407/102400000000000000) := imul_nn (11319176838142463511/512000000000000000) (2268180849994631407/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3416199/1048576) (3460985/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1679/512) (22393/1048576) (by norm_num) hx5
  have hc5r : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1974752797/2000000000) := cos_encl2 _ (1679/512) (isub (-9934652217/10000000000) (-1974752797/2000000000) (imul_py (-4952668733/5000000000) (-618942421/625000000) pt52.1 hd5.1 (by norm_num)) (imul_nx (-29314751/10000000000) (29314751/10000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534557/39062500) := sin_encl2 _ (1679/512) (iadd (-316845807/2000000000) (-4534557/39062500) (imul_py (-1372694323/10000000000) (-171547663/1250000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-26441839/1250000000) (26441839/1250000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1974752797/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534557/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3543033189/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3433866929/10000000000) := imul_px (-3543033189/10000000000) (-3433866929/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-70623711/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-403715617/10000000000) := imul_px (-70623711/1250000000) (-403715617/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-62146171/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (167635973/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (434001913/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1393672681/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5050253239968704377/204800000000000000) := imul_nn (12601444347074341993/512000000000000000) (5050253239968704377/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6042291/1048576) (6092109/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5925/1024) (24909/1048576) (by norm_num) hx6
  have hc6r : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8903191499/10000000000) := cos_encl2 _ (5925/1024) (isub (8674165551/10000000000) (8903191499/10000000000) (imul_nn (8787438479/10000000000) (8789918571/10000000000) pt55.1 hd6.1 (by norm_num)) (imul_nx (-3539779/312500000) (3539779/312500000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2279108619/5000000000) := sin_encl2 _ (5925/1024) (iadd (-4977172969/10000000000) (-2279108619/5000000000) (imul_py (-2384183903/5000000000) (-4767022401/10000000000) pt55.2 hd6.1 (by norm_num)) (imul_px (-208805163/10000000000) (208805163/10000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8903191499/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2279108619/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1338245409/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2825157977/10000000000) := imul_nn (1338245409/5000000000) (2825157977/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-157935499/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1406478411/10000000000) := imul_px (-157935499/1000000000) (-1406478411/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (638049619/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3160429923/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (23626183/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1380866951/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp89 rp90 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6855927932662270743/256000000000000000) := imul_nn (13685586078299447507/512000000000000000) (6855927932662270743/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (837227/524288) (864149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3323/2048) (13461/524288) (by norm_num) hx7
  have hc7r : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816701/10000000000) := cos_encl2 _ (3323/2048) (isub (-386897937/5000000000) (-260816701/10000000000) (imul_py (-258695777/5000000000) (-517221021/10000000000) pt58.1 hd7.1 (by norm_num)) (imul_px (-1602527/62500000) (1602527/62500000) pt58.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1999978053/2000000000) := sin_encl2 _ (3323/2048) (iadd (4985015413/5000000000) (1999978053/2000000000) (imul_nn (9983314761/10000000000) (998660633/1000000000) pt58.2 hd7.1 (by norm_num)) (imul_nx (-2656787/2000000000) (2656787/2000000000) pt58.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-260816701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1999978053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-111225833/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-36367177/5000000000) := imul_px (-111225833/5000000000) (-36367177/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (695089453/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2874779149/10000000000) := imul_nn (695089453/2500000000) (2874779149/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (232974681/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3087695569/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3371012387/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (42556461/100000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29305569646906485611/1024000000000000000) := imul_nn (14624712362627710733/512000000000000000) (29305569646906485611/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (449709/131072) (456915/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7083/2048) (3603/131072) (by norm_num) hx8
  have hc8r : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1882559501/2000000000) := cos_encl2 _ (7083/2048) (isub (-9587711277/10000000000) (-1882559501/2000000000) (imul_py (-4751024699/5000000000) (-1187307423/1250000000) pt61.1 hd8.1 (by norm_num)) (imul_nx (-85661879/10000000000) (85661879/10000000000) pt61.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1426940247/5000000000) := sin_encl2 _ (7083/2048) (iadd (-3377455997/10000000000) (-1426940247/5000000000) (imul_py (-311625693/1000000000) (-3115079561/10000000000) pt61.2 hd8.1 (by norm_num)) (imul_nx (-261199067/10000000000) (261199067/10000000000) pt61.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1882559501/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1426940247/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-632576639/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2404726443/10000000000) := imul_px (-632576639/2500000000) (-2404726443/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-891349229/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-729092693/10000000000) := imul_px (-891349229/10000000000) (-729092693/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-100279873/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (341484563/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1239831579/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3526553407/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30965485968411905323/1024000000000000000) := imul_nn (3863270113099763093/128000000000000000) (30965485968411905323/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1323579/262144) (1338821/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (325/64) (7621/262144) (by norm_num) hx9
  have hc9r : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1923928763/5000000000) := cos_encl2 _ (325/64) (isub (3303365777/10000000000) (1923928763/5000000000) (imul_nn (3574855991/10000000000) (223522957/625000000) pt64.1 hd9.1 (by norm_num)) (imul_nx (-135745107/5000000000) (135745107/5000000000) pt64.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2307672511/2500000000) := sin_encl2 _ (325/64) (iadd (-9442579329/10000000000) (-2307672511/2500000000) (imul_py (-1867721573/2000000000) (-2333665377/2500000000) pt64.2 hd9.1 (by norm_num)) (imul_px (-12996433/1250000000) (12996433/1250000000) pt64.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1923928763/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2307672511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (781150593/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (941689367/10000000000) := imul_nn (781150593/10000000000) (941689367/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2310890279/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2182791581/10000000000) := imul_px (-2310890279/10000000000) (-2182791581/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (580590847/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1624658493/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (168772879/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (671880913/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16225165857788830617/512000000000000000) := imul_nn (1619408095902054263/51200000000000000) (16225165857788830617/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (287489/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (499/2048) (32001/1048576) (by norm_num) hx10
  have hc10r : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (391130353/400000000) := cos_encl2 _ (499/2048) (isub (9626488349/10000000000) (391130353/400000000) (imul_nn (9700113909/10000000000) (1940926653/2000000000) pt67.1 hd10.1 (by norm_num)) (imul_px (-1840639/250000000) (1840639/250000000) pt67.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (677164523/2500000000) := sin_encl2 _ (499/2048) (iadd (2115192301/10000000000) (677164523/2500000000) (imul_nn (120568173/500000000) (2412486933/10000000000) pt67.2 hd10.1 (by norm_num)) (imul_px (-296171159/10000000000) (296171159/10000000000) pt67.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (391130353/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (677164523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (424861719/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2236849467/10000000000) := imul_nn (424861719/2000000000) (2236849467/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (466766387/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (309812847/5000000000) := imul_nn (466766387/10000000000) (309812847/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1352449721/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (96537699/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (317769633/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (3067793/15625000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11r : (8432198726792176661/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33793538079560013459/1024000000000000000) := imul_nn (8432198726792176661/256000000000000000) (33793538079560013459/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1596295/1048576) (1663097/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3183/2048) (33401/1048576) (by norm_num) hx11
  have hc11r : (-1220909/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (121114087/2500000000) := cos_encl2 _ (3183/2048) (isub (-1220909/80000000) (121114087/2500000000) (imul_nn (82939631/5000000000) (165963461/10000000000) pt70.1 hd11.1 (by norm_num)) (imul_px (-318492887/10000000000) (318492887/10000000000) pt70.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9988263579/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10003909259/10000000000) := sin_encl2 _ (3183/2048) (iadd (9988263579/10000000000) (10003909259/10000000000) (imul_nn (4996775063/5000000000) (1249827839/1250000000) pt70.2 hd11.1 (by norm_num)) (imul_px (-5286547/10000000000) (5286547/10000000000) pt70.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1220909/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (121114087/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9988263579/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (10003909259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-16421827/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (52129411/5000000000) := imul_px (-16421827/5000000000) (52129411/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (103525111/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (538230013/2500000000) := imul_nn (103525111/500000000) (538230013/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (668013947/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1982883391/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1353020743/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1029076893/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12r : (17476348467952414079/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35019789415474869049/1024000000000000000) := imul_nn (17476348467952414079/512000000000000000) (35019789415474869049/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2849571/1048576) (2918621/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5633/2048) (34525/1048576) (by norm_num) hx12
  have hc12r : (-9370401843/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4557179757/5000000000) := cos_encl2 _ (5633/2048) (isub (-9370401843/10000000000) (-4557179757/5000000000) (imul_py (-1155610783/1250000000) (-9239875093/10000000000) pt73.1 hd12.1 (by norm_num)) (imul_px (-125515579/10000000000) (125515579/10000000000) pt73.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (70112729/200000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (514561219/1250000000) := sin_encl2 _ (5633/2048) (iadd (70112729/200000000) (514561219/1250000000) (imul_nn (3810029931/10000000000) (3812096271/10000000000) pt73.2 hd12.1 (by norm_num)) (imul_nx (-304393481/10000000000) (304393481/10000000000) pt73.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9370401843/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4557179757/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (70112729/200000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (514561219/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-953625923/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-356897143/2000000000) := imul_px (-953625923/5000000000) (-356897143/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (686362893/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (209467609/2500000000) := imul_nn (686362893/10000000000) (209467609/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (382401971/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (2181281067/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3392404379/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (619272251/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-195974471/2500000000) (-52580271/2000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (23299589841/5000000000) (4261427653/625000000) hT hI12 (by norm_num)
  have e3 := icmul (-2860877769/1250000000) (-1070691429/500000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (11464129823/5000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (46506112513/10000000000) := iadd (11464129823/5000000000) (46506112513/10000000000) (iadd (22907640899/5000000000) (67919941093/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (5252798949/5000000000) (30020306717/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-890203861/5000000000) (-233227801/2000000000) hM hI12 (by norm_num)
  have f3 := icmul (2059088679/2500000000) (628402827/625000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1617291671/10000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (23564359723/10000000000) := isub (1617291671/10000000000) (23564359723/10000000000) (isub (11671736903/10000000000) (31800714439/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (153354241/2500000000) (685418633/10000000000) hM hr12 (by norm_num)
  have u2 := imul_nn (9428105911/10000000000) (11531355523/10000000000) hT hi12 (by norm_num)
  have hY := iadd (80332183/80000000) (3054193539/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-26248926041/10000000000) (-4902456263/2000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-37638711/1250000000) (-58984311/2500000000) hM hi12 (by norm_num)
  have hYI := isub (-26012988797/10000000000) (-24211171627/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1179199219/5000000000) (-2202148437/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-948238110543/5000000000) (-1889069252013/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (38633422851/10000000000) (10752105713/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (168550854743/5000000000) (361705777357/10000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (2651654787/10000000000) (3603548601/10000000000) hwi hi12 (by norm_num)
  have hZ := iadd (339753364273/10000000000) (182654662979/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2050697347/2500000000) (-6894079119/10000000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-158900135823/10000000000) (-16207337961/1250000000) hw hi12 (by norm_num)
  have hZI := isub (1214559143/100000000) (593773659/39062500) g3 g4 (by norm_num)
  have hPR2 : (19179270931/10000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (11005555349/2500000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14566321333/10000000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (18813225869/5000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19179270931/10000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (14566321333/10000000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (41/64) (21/32) (14093/1024) (3414835/16777216) (19179270931/10000000000) (14566321333/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (41/64)) (h3 : (14093/1024) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14093/1024) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-23/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10761491/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_mid 2 (by norm_num) rp44 rp45 h1 h2
  have hx2r : (4884261607809092151/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (4884261607809092151/512000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3414569/1048576) (3433943/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (209/64) (9687/1048576) (by norm_num) hx2
  have hc2r : (-3973843/4000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982265189/2000000000) := cos_encl2 _ (209/64) (isub (-3973843/4000000) (-1982265189/2000000000) (imul_py (-9923178447/10000000000) (-4961377499/5000000000) pt101.1 hd2.1 (by norm_num)) (imul_nx (-11429053/10000000000) (11429053/10000000000) pt101.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1328818451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1145420187/10000000000) := sin_encl2 _ (209/64) (iadd (-1328818451/10000000000) (-1145420187/10000000000) (imul_py (-309286429/2500000000) (-618546461/5000000000) pt101.2 hd2.1 (by norm_num)) (imul_nx (-18334547/2000000000) (18334547/2000000000) pt101.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3973843/4000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1982265189/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1328818451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1145420187/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6441797367/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3178734927/5000000000) := imul_px (-6441797367/10000000000) (-3178734927/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-17232647/200000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-734712423/10000000000) := imul_px (-17232647/200000000) (-734712423/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3558202633/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1821265073/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-17232647/200000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-734712423/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4149865/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (2110859/4194304) := rpow_mid 3 (by norm_num) rp47 rp48 h1 h2
  have hx3r : (7741371492093269777/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (7741371492093269777/512000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (334663/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5259/2048) (1913/131072) (by norm_num) hx3
  have hc3r : (-8478084979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8318758011/10000000000) := cos_encl2 _ (5259/2048) (isub (-8478084979/10000000000) (-8318758011/10000000000) (imul_py (-8398868767/10000000000) (-8397974223/10000000000) pt102.1 hd3.1 (by norm_num)) (imul_px (-19804053/2500000000) (19804053/2500000000) pt102.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1060891011/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1387549163/2500000000) := sin_encl2 _ (5259/2048) (iadd (1060891011/2000000000) (1387549163/2500000000) (imul_nn (1356759203/2500000000) (1085522979/2000000000) pt102.2 hd3.1 (by norm_num)) (imul_nx (-122581757/10000000000) (122581757/10000000000) pt102.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8478084979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8318758011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1060891011/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1387549163/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4266748901/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2057655019/5000000000) := imul_px (-4266748901/10000000000) (-2057655019/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (656031739/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (698309097/2500000000) := imul_nn (656031739/2500000000) (698309097/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-177136567/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-118194973/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (881247303/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (411704793/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1725699/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7053953/16777216) := rpow_mid 4 (by norm_num) rp50 rp51 h1 h2
  have hx4r : (9768523215624737547/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (9768523215624737547/512000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (240741/1048576) (279451/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (127/512) (19355/1048576) (by norm_num) hx4
  have hc4r : (9646969089/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4869627589/5000000000) := cos_encl2 _ (127/512) (isub (9646969089/10000000000) (4869627589/5000000000) (imul_nn (1211535803/1250000000) (9693937843/10000000000) pt103.1 hd4.1 (by norm_num)) (imul_px (-9063467/2000000000) (9063467/2000000000) pt103.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (455151663/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (164627817/625000000) := sin_encl2 _ (127/512) (iadd (455151663/2000000000) (164627817/625000000) (imul_nn (613673143/2500000000) (491022163/2000000000) pt103.2 hd4.1 (by norm_num)) (imul_px (-178934257/10000000000) (178934257/10000000000) pt103.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9646969089/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4869627589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (455151663/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (164627817/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (793827291/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (818970779/2000000000) := imul_nn (793827291/2000000000) (818970779/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (18726701/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1107479939/10000000000) := imul_nn (18726701/200000000) (1107479939/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3260590187/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3622074003/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (337353707/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (49468811/156250000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (2991659/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (383481/1048576) := rpow_mid 5 (by norm_num) rp53 rp54 h1 h2
  have hx5r : (22681808499920622531/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (22681808499920622531/1024000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1730395/524288) (1752741/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6803/2048) (11173/524288) (by norm_num) hx5
  have hc5r : (-9876297479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9797680751/10000000000) := cos_encl2 _ (6803/2048) (isub (-9876297479/10000000000) (-9797680751/10000000000) (imul_py (-9838106111/10000000000) (-9835872119/10000000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-4773921/1250000000) (4773921/1250000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2001770741/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1582047847/10000000000) := sin_encl2 _ (6803/2048) (iadd (-2001770741/10000000000) (-1582047847/10000000000) (imul_py (-1792112767/10000000000) (-1791705821/10000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-104828987/5000000000) (104828987/5000000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9876297479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9797680751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2001770741/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1582047847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3611919817/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-436772701/1250000000) := imul_px (-3611919817/10000000000) (-436772701/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-14641591/200000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-56421133/1000000000) := imul_px (-14641591/200000000) (-56421133/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-35132963/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (25578479/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (983375053/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1300896287/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (665467/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1368723/4194304) := rpow_mid 6 (by norm_num) rp56 rp57 h1 h2
  have hx6r : (25251266199817816253/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (25251266199817816253/1024000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (380755/65536) (383853/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (11947/2048) (1549/65536) (by norm_num) hx6
  have hc6r : (4450282559/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108564119/10000000000) := cos_encl2 _ (11947/2048) (isub (4450282559/5000000000) (9108564119/10000000000) (imul_nn (9003306833/10000000000) (2251455601/2500000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-20548343/2000000000) (20548343/2000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4559717059/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4132782071/10000000000) := sin_encl2 _ (11947/2048) (iadd (-4559717059/10000000000) (-4132782071/10000000000) (imul_py (-4346856663/10000000000) (-4345642467/10000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-53215099/2500000000) (53215099/2500000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4450282559/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9108564119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4559717059/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4132782071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1412160961/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (743097139/2500000000) := imul_nn (1412160961/5000000000) (743097139/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-371991969/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-655705949/5000000000) := imul_px (-371991969/2500000000) (-655705949/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (618248073/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3100280951/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (47878223/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (322595169/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4823127/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4972031/16777216) := rpow_mid 7 (by norm_num) rp59 rp60 h1 h2
  have hx7r : (27423711730623363247/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (27423711730623363247/1024000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (864087/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (857/512) (13481/524288) (by norm_num) hx7
  have hc7r : (-1284262141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-772389961/10000000000) := cos_encl2 _ (857/512) (isub (-1284262141/10000000000) (-772389961/10000000000) (imul_py (-1028496051/10000000000) (-1028156051/10000000000) pt106.1 hd7.1 (by norm_num)) (imul_px (-25576609/1000000000) (25576609/1000000000) pt106.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4958617621/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4986707433/5000000000) := sin_encl2 _ (857/512) (iadd (4958617621/5000000000) (4986707433/5000000000) (imul_nn (9943680927/10000000000) (9946969181/10000000000) pt106.2 hd7.1 (by norm_num)) (imul_nx (-5289137/2000000000) (5289137/2000000000) pt106.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1284262141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-772389961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4958617621/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4986707433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-380598973/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-222047261/10000000000) := imul_px (-380598973/10000000000) (-222047261/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1425507219/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (738920687/2500000000) := imul_nn (1425507219/5000000000) (738920687/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2092393319/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (287823369/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (832449167/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (66344741/156250000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2213847/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4573923/16777216) := rpow_mid 8 (by norm_num) rp62 rp63 h1 h2
  have hx8r : (29305569646880751793/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (29305569646880751793/1024000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (913717/262144) (928203/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7195/2048) (7243/262144) (by norm_num) hx8
  have hc8r : (-4708916043/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9213628529/10000000000) := cos_encl2 _ (7195/2048) (isub (-4708916043/5000000000) (-9213628529/10000000000) (imul_py (-372700343/400000000) (-232848801/250000000) pt107.1 hd8.1 (by norm_num)) (imul_nx (-100323511/10000000000) (100323511/10000000000) pt107.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1944211947/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3372155159/10000000000) := sin_encl2 _ (7195/2048) (iadd (-1944211947/5000000000) (-3372155159/10000000000) (imul_py (-907745627/2500000000) (-725919309/2000000000) pt107.2 hd8.1 (by norm_num)) (imul_nx (-128720693/5000000000) (128720693/5000000000) pt107.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4708916043/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9213628529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1944211947/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3372155159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2567555833/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1215789549/5000000000) := imul_px (-2567555833/10000000000) (-1215789549/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-530044779/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-889949271/10000000000) := imul_px (-530044779/5000000000) (-889949271/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-237581257/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (3489489/78125000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (226970711/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3356114153/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4105897/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (132791/524288) := rpow_mid 9 (by norm_num) rp65 rp66 h1 h2
  have hx9r : (7741371492096539353/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (7741371492096539353/256000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5354609/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5259/1024) (30607/1048576) (by norm_num) hx9
  have hc9r : (1920163639/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (874864249/2000000000) := cos_encl2 _ (5259/1024) (isub (1920163639/5000000000) (874864249/2000000000) (imul_nn (410644921/1000000000) (4108199313/10000000000) pt108.1 hd9.1 (by norm_num)) (imul_nx (-66530483/2500000000) (66530483/2500000000) pt108.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2309269931/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8993366429/10000000000) := sin_encl2 _ (5259/1024) (iadd (-2309269931/2500000000) (-8993366429/10000000000) (imul_py (-9117165043/10000000000) (-911328111/1000000000) pt108.2 hd9.1 (by norm_num)) (imul_px (-119914681/10000000000) (119914681/10000000000) pt108.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1920163639/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (874864249/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2309269931/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8993366429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (469922669/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (55396127/500000000) := imul_nn (469922669/5000000000) (55396127/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2339555843/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-275118919/1250000000) := imul_px (-2339555843/10000000000) (-275118919/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (58085353/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (388644283/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-69848733/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1155162801/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (959477/4194304) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3978507/16777216) := rpow_mid 10 (by norm_num) rp68 rp69 h1 h2
  have hx10r : (3245033171555189923/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (3245033171555189923/102400000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (143565/524288) (175411/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (623/2048) (15923/524288) (by norm_num) hx10
  have hc10r : (9445501833/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1203980041/1250000000) := cos_encl2 _ (623/2048) (isub (9445501833/10000000000) (1203980041/1250000000) (imul_nn (4768235501/5000000000) (9540871159/10000000000) pt109.1 hd10.1 (by norm_num)) (imul_px (-90969169/10000000000) (90969169/10000000000) pt109.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2704148109/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (25664497/78125000) := sin_encl2 _ (623/2048) (iadd (2704148109/10000000000) (25664497/78125000) (imul_nn (1496955581/5000000000) (2995292563/10000000000) pt109.2 hd10.1 (by norm_num)) (imul_px (-289763053/10000000000) (289763053/10000000000) pt109.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9445501833/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1203980041/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2704148109/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (25664497/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2160726013/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1142035251/5000000000) := imul_nn (2160726013/10000000000) (1142035251/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (123718639/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (155801973/2000000000) := imul_nn (123718639/2000000000) (155801973/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2625408837/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1919323817/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (274372231/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (967086333/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (451323/2097152) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3748433/16777216) := rpow_mid 11 (by norm_num) rp71 rp72 h1 h2
  have hx11r : (16896769039767118681/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (846457031298139839/25600000000000000) := imul_nn (16896769039767118681/512000000000000000) (846457031298139839/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1662587/1048576) (1728901/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (207/128) (33157/1048576) (by norm_num) hx11
  have hc11r : (-779614941/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-147643911/10000000000) := cos_encl2 _ (207/128) (isub (-779614941/10000000000) (-147643911/10000000000) (imul_py (-9274907/200000000) (-231756751/5000000000) pt110.1 hd11.1 (by norm_num)) (imul_px (-315869591/10000000000) (315869591/10000000000) pt110.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (623098943/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500976327/2500000000) := sin_encl2 _ (207/128) (iadd (623098943/625000000) (2500976327/2500000000) (imul_nn (9984247171/10000000000) (399569649/400000000) pt110.2 hd11.1 (by norm_num)) (imul_nx (-14664083/10000000000) (14664083/10000000000) pt110.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-779614941/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-147643911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (623098943/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2500976327/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-174184703/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-3971761/1250000000) := imul_px (-174184703/10000000000) (-3971761/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (2145529817/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1117556357/5000000000) := imul_nn (2145529817/10000000000) (1117556357/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1225612067/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1903436773/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2694274279/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (208464269/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1707415/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3550029/16777216) := rpow_mid 12 (by norm_num) rp74 rp75 h1 h2
  have hx12r : (35019789415449078859/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (877172047375479229/25600000000000000) := imul_nn (35019789415449078859/1024000000000000000) (877172047375479229/25600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1459137/524288) (1493567/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5767/2048) (17215/524288) (by norm_num) hx12
  have hc12r : (-4789702877/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9364188477/10000000000) := cos_encl2 _ (5767/2048) (isub (-4789702877/5000000000) (-9364188477/10000000000) (imul_py (-473717539/500000000) (-9469243451/10000000000) pt111.1 hd12.1 (by norm_num)) (imul_px (-52527487/5000000000) (52527487/5000000000) pt111.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1443332837/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (87764279/250000000) := sin_encl2 _ (5767/2048) (iadd (1443332837/5000000000) (87764279/250000000) (imul_nn (1598878023/5000000000) (799870197/2500000000) pt111.2 hd12.1 (by norm_num)) (imul_nx (-77772593/2500000000) (77772593/2500000000) pt111.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4789702877/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9364188477/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1443332837/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (87764279/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2026985183/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-952992193/5000000000) := imul_px (-2026985183/10000000000) (-952992193/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (587551149/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (3714153/50000000) := imul_nn (587551149/10000000000) (3714153/50000000) hp12 hs12 (by norm_num)
  have hS12 : (424238951/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (47522229/250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (820456357/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (245605799/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (811035/4194304) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (1688401/8388608) := rpow_mid 13 (by norm_num) rp77 rp78 h1 h2
  have hx13r : (36147831294692221707/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (90542712318423779/2560000000000000) := imul_nn (36147831294692221707/1024000000000000000) (90542712318423779/2560000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1018321/262144) (1036079/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8025/2048) (8879/262144) (by norm_num) hx13
  have hc13r : (-7368602023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-430600789/625000000) := cos_encl2 _ (8025/2048) (isub (-7368602023/10000000000) (-430600789/625000000) (imul_py (-3565576291/5000000000) (-1425412413/2000000000) pt112.1 hd13.1 (by norm_num)) (imul_nx (-237449441/10000000000) (237449441/10000000000) pt112.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7252005201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1691227423/2500000000) := sin_encl2 _ (8025/2048) (iadd (-7252005201/10000000000) (-1691227423/2500000000) (imul_py (-1752617023/2500000000) (-7006446801/10000000000) pt112.2 hd13.1 (by norm_num)) (imul_nx (-241537109/10000000000) (241537109/10000000000) pt112.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-7368602023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-430600789/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7252005201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1691227423/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-370775313/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1332215541/10000000000) := imul_px (-370775313/2500000000) (-1332215541/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-29192669/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1308102257/10000000000) := imul_px (-29192669/200000000) (-1308102257/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1058862301/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (568673619/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (911095989/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3604013723/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1546861/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (805991/4194304) := rpow_mid 14 (by norm_num) rp114 rp115 h1 h2
  have hx14r : (464902936828182647/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (116448404669312707/3200000000000000) := imul_nn (464902936828182647/12800000000000000) (116448404669312707/3200000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2571429/524288) (2607963/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2529/512) (18267/524288) (by norm_num) hx14
  have hc14r : (382068309/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2590652093/10000000000) := cos_encl2 _ (2529/512) (isub (382068309/2000000000) (2590652093/10000000000) (imul_nn (2249813623/10000000000) (450236003/2000000000) pt113.1 hd14.1 (by norm_num)) (imul_nx (-169736039/5000000000) (169736039/5000000000) pt113.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9821749643/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9658966631/10000000000) := sin_encl2 _ (2529/512) (iadd (-9821749643/10000000000) (-9658966631/10000000000) (imul_py (-974331507/1000000000) (-2434350301/2500000000) pt113.2 hd14.1 (by norm_num)) (imul_px (-78434573/10000000000) (78434573/10000000000) pt113.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (382068309/2000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2590652093/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9821749643/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9658966631/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (88066841/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (62228509/1250000000) := imul_nn (88066841/2500000000) (62228509/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-943689563/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-890557693/5000000000) := imul_px (-943689563/5000000000) (-890557693/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-706594937/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (1066501691/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-16296787/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1822898337/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (1479981/8388608) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (771975/4194304) := rpow_mid 15 (by norm_num) rp117 rp118 h1 h2
  have hx15r : (38164551484120212203/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (3734147347614827/100000000000000) := imul_nn (38164551484120212203/1024000000000000000) (3734147347614827/100000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3069047/524288) (3106697/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6031/1024) (18825/524288) (by norm_num) hx15
  have hc15r : (9091949051/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (937326957/1000000000) := cos_encl2 _ (6031/1024) (isub (9091949051/10000000000) (937326957/1000000000) (imul_nn (9229632613/10000000000) (1154448251/1250000000) pt116.1 hd15.1 (by norm_num)) (imul_nx (-68841781/5000000000) (68841781/5000000000) pt116.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1041546147/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3500489853/10000000000) := sin_encl2 _ (6031/1024) (iadd (-1041546147/2500000000) (-3500489853/10000000000) (imul_py (-958643283/2500000000) (-3832101309/10000000000) pt116.2 hd15.1 (by norm_num)) (imul_px (-5181429/156250000) (5181429/156250000) pt116.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9091949051/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (937326957/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1041546147/2500000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-3500489853/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1604069691/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (26955939/156250000) := imul_nn (1604069691/10000000000) (26955939/156250000) hp15 hc15 (by norm_num)
  have hi15 : (-766799533/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-123516523/2000000000) := imul_px (-766799533/10000000000) (-123516523/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (448737377/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2791681787/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-831986681/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (602657861/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have e1 := imul_py (-1046880671/10000000000) (-322529989/10000000000) hM hS15 (by norm_num)
  have e2 := imul_px (-1434039543/1250000000) (16620173823/10000000000) hT hI15 (by norm_num)
  have e3 := icmul (4812209073/2000000000) (80867817/31250000) (((15:ℕ)):ℝ) (by positivity) hr15 (by norm_num)
  have hPR : (230836967/200000000) ≤ PRe 15 σ t ∧ PRe 15 σ t ≤ (21087672637/5000000000) := iadd (230836967/200000000) (21087672637/5000000000) (iadd (-2503839403/2000000000) (8148821917/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12351671589/10000000000) (19247337321/5000000000) hT hS15 (by norm_num)
  have f2 := imul_nx (-112998349/2500000000) (155997503/5000000000) hM hI15 (by norm_num)
  have f3 := icmul (-2300398599/2000000000) (-370549569/400000000) (((15:ℕ)):ℝ) (by positivity) hi15 (by norm_num)
  have hPI : (20804117/9765625) ≤ PIm 15 σ t ∧ PIm 15 σ t ≤ (50448661033/10000000000) := isub (20804117/9765625) (50448661033/10000000000) (isub (12039676583/10000000000) (19473334019/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (5/8) ≤ σ ∧ σ ≤ (41/64) := ⟨h1, h2⟩
  have h2s : (1/4) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (9/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-80867817/1250000000) (-115292509/2000000000) hM hr15 (by norm_num)
  have u2 := imul_px (-5286723343/5000000000) (-106245017/125000000) hT hi15 (by norm_num)
  have hY := iadd (-5610194611/5000000000) (-1815212781/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (22076322417/10000000000) (2973577021/1250000000) hT hr15 (by norm_num)
  have v2 := imul_nx (27742969/1250000000) (11501993/400000000) hM hi15 (by norm_num)
  have hYI := isub (1361798287/625000000) (736458513/312500000) v1 v2 (by norm_num)
  have hm := imul_py (-123/512) (-115/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-47594619751/250000000) (-1896363916397/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (34406738281/10000000000) (19390869141/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-65687432537/2000000000) (-304189988139/10000000000) hw hr15 (by norm_num)
  have g2 := imul_px (-2973781881/10000000000) (-106245017/500000000) hwi hi15 (by norm_num)
  have hZ := iadd (-165705472283/5000000000) (-306314888479/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1379770151/2500000000) (3345274149/5000000000) hwi hr15 (by norm_num)
  have g4 := imul_nx (14639517331/1250000000) (72991064397/5000000000) hw hi15 (by norm_num)
  have hZI := isub (-14046304819/1000000000) (-2208511807/200000000) g3 g4 (by norm_num)
  have hPR2 : (14238708387/10000000000) ≤ PRe2 15 σ t ∧ PRe2 15 σ t ≤ (9216758101/2000000000) := PRe2_encl 15 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2184932333/2500000000) ≤ PIm2 15 σ t ∧ PIm2 15 σ t ≤ (9735199809/2500000000) := PIm2_encl 15 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14238708387/10000000000)^2 ≤ PRe2 15 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2184932333/2500000000)^2 ≤ PIm2 15 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 15 σ t (5/8) (41/64) (1765/128) (771975/4194304) (14238708387/10000000000) (2184932333/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp15.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (41/64) ≤ σ) (h2 : σ ≤ (21/32)) (h3 : (14093/1024) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14093/1024) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-23/64) ≤ σ - 1 ∧ σ - 1 ≤ (-11/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10645569/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1345187/2097152) := rpow_mid 2 (by norm_num) rp79 rp80 h1 h2
  have hx2r : (4884261607809092151/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (4884261607809092151/512000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3414569/1048576) (3433943/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (209/64) (9687/1048576) (by norm_num) hx2
  have hc2r : (-3973843/4000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982265189/2000000000) := cos_encl2 _ (209/64) (isub (-3973843/4000000) (-1982265189/2000000000) (imul_py (-9923178447/10000000000) (-4961377499/5000000000) pt101.1 hd2.1 (by norm_num)) (imul_nx (-11429053/10000000000) (11429053/10000000000) pt101.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1328818451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1145420187/10000000000) := sin_encl2 _ (209/64) (iadd (-1328818451/10000000000) (-1145420187/10000000000) (imul_py (-309286429/2500000000) (-618546461/5000000000) pt101.2 hd2.1 (by norm_num)) (imul_nx (-18334547/2000000000) (18334547/2000000000) pt101.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3973843/4000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1982265189/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1328818451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1145420187/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-398275401/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-125779753/200000000) := imul_px (-398275401/625000000) (-125779753/200000000) hp2 hc2 (by norm_num)
  have hi2 : (-426175429/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-363399077/5000000000) := imul_px (-426175429/5000000000) (-363399077/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (226724599/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (74220247/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-426175429/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-363399077/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4079237/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8299735/16777216) := rpow_mid 3 (by norm_num) rp81 rp82 h1 h2
  have hx3r : (7741371492093269777/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (7741371492093269777/512000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (334663/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5259/2048) (1913/131072) (by norm_num) hx3
  have hc3r : (-8478084979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8318758011/10000000000) := cos_encl2 _ (5259/2048) (isub (-8478084979/10000000000) (-8318758011/10000000000) (imul_py (-8398868767/10000000000) (-8397974223/10000000000) pt102.1 hd3.1 (by norm_num)) (imul_px (-19804053/2500000000) (19804053/2500000000) pt102.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1060891011/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1387549163/2500000000) := sin_encl2 _ (5259/2048) (iadd (1060891011/2000000000) (1387549163/2500000000) (imul_nn (1356759203/2500000000) (1085522979/2000000000) pt102.2 hd3.1 (by norm_num)) (imul_nx (-122581757/10000000000) (122581757/10000000000) pt102.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8478084979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8318758011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1060891011/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1387549163/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4194132009/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4045270141/10000000000) := imul_px (-4194132009/10000000000) (-4045270141/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (322433253/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2745697583/10000000000) := imul_nn (322433253/1250000000) (2745697583/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-22661537/400000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-334257791/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (863557583/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2018899429/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1688721/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6902801/16777216) := rpow_mid 4 (by norm_num) rp83 rp84 h1 h2
  have hx4r : (9768523215624737547/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (9768523215624737547/512000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (240741/1048576) (279451/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (127/512) (19355/1048576) (by norm_num) hx4
  have hc4r : (9646969089/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4869627589/5000000000) := cos_encl2 _ (127/512) (isub (9646969089/10000000000) (4869627589/5000000000) (imul_nn (1211535803/1250000000) (9693937843/10000000000) pt103.1 hd4.1 (by norm_num)) (imul_px (-9063467/2000000000) (9063467/2000000000) pt103.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (455151663/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (164627817/625000000) := sin_encl2 _ (127/512) (iadd (455151663/2000000000) (164627817/625000000) (imul_nn (613673143/2500000000) (491022163/2000000000) pt103.2 hd4.1 (by norm_num)) (imul_px (-178934257/10000000000) (178934257/10000000000) pt103.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9646969089/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4869627589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (455151663/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (164627817/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1942043219/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4007109427/10000000000) := imul_nn (1942043219/5000000000) (4007109427/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (458135707/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (8669991/80000000) := imul_nn (458135707/5000000000) (8669991/80000000) hp4 hs4 (by norm_num)
  have hS4 : (3317548013/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (918212909/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (132169329/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (193915519/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (729341/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5983323/16777216) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (22681808499920622531/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (22681808499920622531/1024000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1730395/524288) (1752741/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6803/2048) (11173/524288) (by norm_num) hx5
  have hc5r : (-9876297479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9797680751/10000000000) := cos_encl2 _ (6803/2048) (isub (-9876297479/10000000000) (-9797680751/10000000000) (imul_py (-9838106111/10000000000) (-9835872119/10000000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-4773921/1250000000) (4773921/1250000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2001770741/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1582047847/10000000000) := sin_encl2 _ (6803/2048) (iadd (-2001770741/10000000000) (-1582047847/10000000000) (imul_py (-1792112767/10000000000) (-1791705821/10000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-104828987/5000000000) (104828987/5000000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9876297479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9797680751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2001770741/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1582047847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-704444383/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1703703469/5000000000) := imul_px (-704444383/2000000000) (-1703703469/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-713899191/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-550199679/10000000000) := imul_px (-713899191/10000000000) (-550199679/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-102336951/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (132722349/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1929487389/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (20419589/80000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5176759/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (5323741/16777216) := rpow_mid 6 (by norm_num) rp87 rp88 h1 h2
  have hx6r : (25251266199817816253/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (25251266199817816253/1024000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (380755/65536) (383853/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (11947/2048) (1549/65536) (by norm_num) hx6
  have hc6r : (4450282559/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108564119/10000000000) := cos_encl2 _ (11947/2048) (isub (4450282559/5000000000) (9108564119/10000000000) (imul_nn (9003306833/10000000000) (2251455601/2500000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-20548343/2000000000) (20548343/2000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4559717059/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4132782071/10000000000) := sin_encl2 _ (11947/2048) (iadd (-4559717059/10000000000) (-4132782071/10000000000) (imul_py (-4346856663/10000000000) (-4345642467/10000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-53215099/2500000000) (53215099/2500000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4450282559/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9108564119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4559717059/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4132782071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (549269683/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1445163377/5000000000) := imul_nn (549269683/2000000000) (1445163377/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-144688801/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-318801653/2500000000) := imul_px (-144688801/1000000000) (-318801653/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2541674513/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (788942863/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (482599379/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1277242013/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (146209/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (1205783/4194304) := rpow_mid 7 (by norm_num) rp89 rp90 h1 h2
  have hx7r : (27423711730623363247/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (27423711730623363247/1024000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (864087/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (857/512) (13481/524288) (by norm_num) hx7
  have hc7r : (-1284262141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-772389961/10000000000) := cos_encl2 _ (857/512) (isub (-1284262141/10000000000) (-772389961/10000000000) (imul_py (-1028496051/10000000000) (-1028156051/10000000000) pt106.1 hd7.1 (by norm_num)) (imul_px (-25576609/1000000000) (25576609/1000000000) pt106.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4958617621/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4986707433/5000000000) := sin_encl2 _ (857/512) (iadd (4958617621/5000000000) (4986707433/5000000000) (imul_nn (9943680927/10000000000) (9946969181/10000000000) pt106.2 hd7.1 (by norm_num)) (imul_nx (-5289137/2000000000) (5289137/2000000000) pt106.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1284262141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-772389961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4958617621/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4986707433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-184600527/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-8615903/400000000) := imul_px (-184600527/5000000000) (-8615903/400000000) hp7 hc7 (by norm_num)
  have hi7 : (2765634627/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2867167973/10000000000) := imul_nn (2765634627/10000000000) (2867167973/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2172473459/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2940373877/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1624117003/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2072204993/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4286145/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (4427699/16777216) := rpow_mid 8 (by norm_num) rp91 rp92 h1 h2
  have hx8r : (29305569646880751793/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (29305569646880751793/1024000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (913717/262144) (928203/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7195/2048) (7243/262144) (by norm_num) hx8
  have hc8r : (-4708916043/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9213628529/10000000000) := cos_encl2 _ (7195/2048) (isub (-4708916043/5000000000) (-9213628529/10000000000) (imul_py (-372700343/400000000) (-232848801/250000000) pt107.1 hd8.1 (by norm_num)) (imul_nx (-100323511/10000000000) (100323511/10000000000) pt107.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1944211947/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3372155159/10000000000) := sin_encl2 _ (7195/2048) (iadd (-1944211947/5000000000) (-3372155159/10000000000) (imul_py (-907745627/2500000000) (-725919309/2000000000) pt107.2 hd8.1 (by norm_num)) (imul_nx (-128720693/5000000000) (128720693/5000000000) pt107.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4708916043/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9213628529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1944211947/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3372155159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2485473497/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1176921959/5000000000) := imul_px (-2485473497/10000000000) (-1176921959/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-128274937/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-861498473/10000000000) := imul_px (-128274937/1250000000) (-861498473/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-156500019/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (586529959/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (222203451/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3282911513/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3967327/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2052951/8388608) := rpow_mid 9 (by norm_num) rp93 rp94 h1 h2
  have hx9r : (7741371492096539353/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (7741371492096539353/256000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5354609/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5259/1024) (30607/1048576) (by norm_num) hx9
  have hc9r : (1920163639/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (874864249/2000000000) := cos_encl2 _ (5259/1024) (isub (1920163639/5000000000) (874864249/2000000000) (imul_nn (410644921/1000000000) (4108199313/10000000000) pt108.1 hd9.1 (by norm_num)) (imul_nx (-66530483/2500000000) (66530483/2500000000) pt108.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2309269931/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8993366429/10000000000) := sin_encl2 _ (5259/1024) (iadd (-2309269931/2500000000) (-8993366429/10000000000) (imul_py (-9117165043/10000000000) (-911328111/1000000000) pt108.2 hd9.1 (by norm_num)) (imul_px (-119914681/10000000000) (119914681/10000000000) pt108.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1920163639/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (874864249/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2309269931/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8993366429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (908126479/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (107053127/1000000000) := imul_nn (908126479/10000000000) (107053127/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-226059819/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-10633357/50000000) := imul_px (-226059819/1000000000) (-10633357/50000000) hp9 hs9 (by norm_num)
  have hS9 : (595126441/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1657061229/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-241023/62500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1156240113/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3702283/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3837913/16777216) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10r : (3245033171555189923/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (3245033171555189923/102400000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (143565/524288) (175411/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (623/2048) (15923/524288) (by norm_num) hx10
  have hc10r : (9445501833/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1203980041/1250000000) := cos_encl2 _ (623/2048) (isub (9445501833/10000000000) (1203980041/1250000000) (imul_nn (4768235501/5000000000) (9540871159/10000000000) pt109.1 hd10.1 (by norm_num)) (imul_px (-90969169/10000000000) (90969169/10000000000) pt109.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2704148109/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (25664497/78125000) := sin_encl2 _ (623/2048) (iadd (2704148109/10000000000) (25664497/78125000) (imul_nn (1496955581/5000000000) (2995292563/10000000000) pt109.2 hd10.1 (by norm_num)) (imul_px (-289763053/10000000000) (289763053/10000000000) pt109.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9445501833/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1203980041/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2704148109/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (25664497/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (208436971/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1101677573/5000000000) := imul_nn (208436971/1000000000) (1101677573/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (596733187/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (751480917/10000000000) := imul_nn (596733187/10000000000) (751480917/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2679496151/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (30883331/80000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (558169507/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (190772103/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (217363/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3610589/16777216) := rpow_mid 11 (by norm_num) rp97 rp98 h1 h2
  have hx11r : (16896769039767118681/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (846457031298139839/25600000000000000) := imul_nn (16896769039767118681/512000000000000000) (846457031298139839/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1662587/1048576) (1728901/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (207/128) (33157/1048576) (by norm_num) hx11
  have hc11r : (-779614941/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-147643911/10000000000) := cos_encl2 _ (207/128) (isub (-779614941/10000000000) (-147643911/10000000000) (imul_py (-9274907/200000000) (-231756751/5000000000) pt110.1 hd11.1 (by norm_num)) (imul_px (-315869591/10000000000) (315869591/10000000000) pt110.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (623098943/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500976327/2500000000) := sin_encl2 _ (207/128) (iadd (623098943/625000000) (2500976327/2500000000) (imul_nn (9984247171/10000000000) (399569649/400000000) pt110.2 hd11.1 (by norm_num)) (imul_nx (-14664083/10000000000) (14664083/10000000000) pt110.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-779614941/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-147643911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (623098943/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2500976327/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-6711171/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-3825703/1250000000) := imul_px (-6711171/400000000) (-3825703/1250000000) hp11 hc11 (by norm_num)
  have hi11 : (16533039/80000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2152919201/10000000000) := imul_nn (16533039/80000000) (2152919201/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (627929219/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3829810751/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1312399691/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4060640231/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (205299/1048576) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3414835/16777216) := rpow_mid 12 (by norm_num) rp99 rp100 h1 h2
  have hx12r : (35019789415449078859/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (877172047375479229/25600000000000000) := imul_nn (35019789415449078859/1024000000000000000) (877172047375479229/25600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1459137/524288) (1493567/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5767/2048) (17215/524288) (by norm_num) hx12
  have hc12r : (-4789702877/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9364188477/10000000000) := cos_encl2 _ (5767/2048) (isub (-4789702877/5000000000) (-9364188477/10000000000) (imul_py (-473717539/500000000) (-9469243451/10000000000) pt111.1 hd12.1 (by norm_num)) (imul_px (-52527487/5000000000) (52527487/5000000000) pt111.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1443332837/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (87764279/250000000) := sin_encl2 _ (5767/2048) (iadd (1443332837/5000000000) (87764279/250000000) (imul_nn (1598878023/5000000000) (799870197/2500000000) pt111.2 hd12.1 (by norm_num)) (imul_nx (-77772593/2500000000) (77772593/2500000000) pt111.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4789702877/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9364188477/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1443332837/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (87764279/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-487448127/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-458349831/2500000000) := imul_px (-487448127/2500000000) (-458349831/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (113035121/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (2858167/40000000) := imul_nn (113035121/2000000000) (2858167/40000000) hp12 hs12 (by norm_num)
  have hS12 : (35120273/625000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1996411427/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3189974987/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4775181981/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1558347/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (3244145/16777216) := rpow_mid 13 (by norm_num) rp119 rp120 h1 h2
  have hx13r : (36147831294692221707/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (90542712318423779/2560000000000000) := imul_nn (36147831294692221707/1024000000000000000) (90542712318423779/2560000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1018321/262144) (1036079/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8025/2048) (8879/262144) (by norm_num) hx13
  have hc13r : (-7368602023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-430600789/625000000) := cos_encl2 _ (8025/2048) (isub (-7368602023/10000000000) (-430600789/625000000) (imul_py (-3565576291/5000000000) (-1425412413/2000000000) pt112.1 hd13.1 (by norm_num)) (imul_nx (-237449441/10000000000) (237449441/10000000000) pt112.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7252005201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1691227423/2500000000) := sin_encl2 _ (8025/2048) (iadd (-7252005201/10000000000) (-1691227423/2500000000) (imul_py (-1752617023/2500000000) (-7006446801/10000000000) pt112.2 hd13.1 (by norm_num)) (imul_nx (-241537109/10000000000) (241537109/10000000000) pt112.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-7368602023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-430600789/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7252005201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1691227423/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-178104739/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-127987947/1000000000) := imul_px (-178104739/1250000000) (-127987947/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-701146019/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-314178369/2500000000) := imul_px (-701146019/5000000000) (-314178369/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-107864193/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (716531957/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1787682949/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (703693701/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-257503673/10000000000) (62021911/2000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (12301667871/5000000000) (1212909553/250000000) hT hI13 (by norm_num)
  have e3 := icmul (-2315361607/1250000000) (-1663843311/1000000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (5822939213/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (6437611713/2000000000) := iadd (5822939213/10000000000) (6437611713/2000000000) (iadd (24345832069/10000000000) (1953059667/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-11898768791/10000000000) (9880303939/10000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-1264449619/10000000000) (-614516013/10000000000) hM hI13 (by norm_num)
  have f3 := icmul (-9114898247/5000000000) (-4084318797/2500000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (505302241/1000000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (7343637513/2500000000) := isub (505302241/1000000000) (7343637513/2500000000) (isub (-5642126389/5000000000) (5572376779/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (41/64) ≤ σ ∧ σ ≤ (21/32) := ⟨h1, h2⟩
  have h2s : (9/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (439958567/10000000000) (4096409/80000000) hM hr13 (by norm_num)
  have u2 := imul_px (-4834073139/2500000000) (-3459152933/2000000000) hT hi13 (by norm_num)
  have hY := iadd (-18896333989/10000000000) (-839185677/500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-19647179021/10000000000) (-8807295591/5000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (431995257/10000000000) (251974351/5000000000) hM hi13 (by norm_num)
  have hYI := isub (-20151127723/10000000000) (-18046586439/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1179199219/5000000000) (-2202148437/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-237967605591/1250000000) (-474079992771/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (19353790283/5000000000) (43090820313/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (121353049977/5000000000) (13562610651/500000000) hw hr13 (by norm_num)
  have g2 := imul_px (-94415491/156250000) (-1216108453/2500000000) hwi hi13 (by norm_num)
  have hZ := iadd (23666350853/1000000000) (33298472401/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1227948689/2000000000) (-4954103769/10000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (119156543123/5000000000) (133480031449/5000000000) hw hi13 (by norm_num)
  have hZI := isub (-273099806343/10000000000) (-48653438003/2000000000) g3 g4 (by norm_num)
  have hPR2 : (3146373951/2000000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (4334383953/1000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3081418961/2500000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (757814177/200000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3146373951/2000000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3081418961/2500000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (41/64) (21/32) (1765/128) (3244145/16777216) (3146373951/2000000000) (3081418961/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (43/64)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (14093/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (14093/1024) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-21/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp121 rp122 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4884261607821916781/512000000000000000) := imul_nn (2437452060435772731/256000000000000000) (4884261607821916781/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (848757/262144) (853643/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3325/1024) (2443/262144) (by norm_num) hx2
  have hc2r : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9934180469/10000000000) := cos_encl2 _ (3325/1024) (isub (-4977117721/5000000000) (-9934180469/10000000000) (imul_py (-9944423873/10000000000) (-4971996019/5000000000) pt43.1 hd2.1 (by norm_num)) (imul_nx (-9811569/10000000000) (9811569/10000000000) pt43.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-960101007/10000000000) := sin_encl2 _ (3325/1024) (iadd (-45819879/400000000) (-960101007/10000000000) (imul_py (-1052821851/10000000000) (-1052776131/10000000000) pt43.2 hd2.1 (by norm_num)) (imul_nx (-23168781/2500000000) (23168781/2500000000) pt43.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9934180469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-960101007/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6316217781/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3117794139/5000000000) := imul_px (-6316217781/10000000000) (-3117794139/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-726847221/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-301323023/5000000000) := imul_px (-726847221/10000000000) (-301323023/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3683782219/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1882205861/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-726847221/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-301323023/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp123 rp124 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15482742984212202907/1024000000000000000) := imul_nn (3863270113098131437/256000000000000000) (15482742984212202907/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323579/524288) (1338821/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (325/128) (7621/524288) (by norm_num) hx3
  have hc3r : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1019474229/1250000000) := cos_encl2 _ (325/128) (isub (-32505557/39062500) (-1019474229/1250000000) (imul_py (-329561737/400000000) (-8238172999/10000000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-82379167/10000000000) (82379167/10000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893525421/5000000000) := sin_encl2 _ (325/128) (iadd (221877129/400000000) (2893525421/5000000000) (imul_nn (5666690169/10000000000) (2833644449/5000000000) pt46.2 hd3.1 (by norm_num)) (imul_nx (-14970243/1250000000) (14970243/1250000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1019474229/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2893525421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2023284181/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3898524263/10000000000) := imul_px (-2023284181/5000000000) (-3898524263/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2651468969/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (56282917/200000000) := imul_nn (2651468969/10000000000) (56282917/200000000) hp3 hs3 (by norm_num)
  have hS3 : (-362786143/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-134112541/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (481155437/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (552874951/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp125 rp126 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (976852321563757627/51200000000000000) := imul_nn (4874904120874815807/256000000000000000) (976852321563757627/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (202413/1048576) (240979/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (433/2048) (19283/1048576) (by norm_num) hx4
  have hc4r : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907959289/5000000000) := cos_encl2 _ (433/2048) (isub (9737082219/10000000000) (4907959289/5000000000) (imul_nn (9775673771/10000000000) (4888663513/5000000000) pt49.1 hd4.1 (by norm_num)) (imul_px (-602993/156250000) (602993/156250000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1139171793/5000000000) := sin_encl2 _ (433/2048) (iadd (1918384483/10000000000) (1139171793/5000000000) (imul_nn (524546653/2500000000) (2098541457/10000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-179802129/10000000000) (179802129/10000000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4907959289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1139171793/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1918181081/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (123503507/312500000) := imul_nn (1918181081/5000000000) (123503507/312500000) hp4 hc4 (by norm_num)
  have hi4 : (755833983/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (458656491/5000000000) := imul_nn (755833983/10000000000) (458656491/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3473576019/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3817999683/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2680455731/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1564406393/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp127 rp128 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2268180849994631407/102400000000000000) := imul_nn (11319176838142463511/512000000000000000) (2268180849994631407/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3416199/1048576) (3460985/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1679/512) (22393/1048576) (by norm_num) hx5
  have hc5r : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1974752797/2000000000) := cos_encl2 _ (1679/512) (isub (-9934652217/10000000000) (-1974752797/2000000000) (imul_py (-4952668733/5000000000) (-618942421/625000000) pt52.1 hd5.1 (by norm_num)) (imul_nx (-29314751/10000000000) (29314751/10000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534557/39062500) := sin_encl2 _ (1679/512) (iadd (-316845807/2000000000) (-4534557/39062500) (imul_py (-1372694323/10000000000) (-171547663/1250000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-26441839/1250000000) (26441839/1250000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1974752797/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534557/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3455045411/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3348590651/10000000000) := imul_px (-3455045411/10000000000) (-3348590651/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-550958719/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-393689787/10000000000) := imul_px (-550958719/10000000000) (-393689787/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (1158163/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (58676129/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (532374253/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2735122999/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp129 rp130 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5050253239968704377/204800000000000000) := imul_nn (12601444347074341993/512000000000000000) (5050253239968704377/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6042291/1048576) (6092109/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5925/1024) (24909/1048576) (by norm_num) hx6
  have hc6r : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8903191499/10000000000) := cos_encl2 _ (5925/1024) (isub (8674165551/10000000000) (8903191499/10000000000) (imul_nn (8787438479/10000000000) (8789918571/10000000000) pt55.1 hd6.1 (by norm_num)) (imul_nx (-3539779/312500000) (3539779/312500000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2279108619/5000000000) := sin_encl2 _ (5925/1024) (iadd (-4977172969/10000000000) (-2279108619/5000000000) (imul_py (-2384183903/5000000000) (-4767022401/10000000000) pt55.2 hd6.1 (by norm_num)) (imul_px (-208805163/10000000000) (208805163/10000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8903191499/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2279108619/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (16266239/62500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2747161463/10000000000) := imul_nn (16266239/62500000) (2747161463/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1535752407/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-273529669/2000000000) := imul_px (-1535752407/10000000000) (-273529669/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (163820553/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (643314099/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (118748921/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (683737327/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp131 rp132 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6855927932662270743/256000000000000000) := imul_nn (13685586078299447507/512000000000000000) (6855927932662270743/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (837227/524288) (864149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3323/2048) (13461/524288) (by norm_num) hx7
  have hc7r : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816701/10000000000) := cos_encl2 _ (3323/2048) (isub (-386897937/5000000000) (-260816701/10000000000) (imul_py (-258695777/5000000000) (-517221021/10000000000) pt58.1 hd7.1 (by norm_num)) (imul_px (-1602527/62500000) (1602527/62500000) pt58.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1999978053/2000000000) := sin_encl2 _ (3323/2048) (iadd (4985015413/5000000000) (1999978053/2000000000) (imul_nn (9983314761/10000000000) (998660633/1000000000) pt58.2 hd7.1 (by norm_num)) (imul_nx (-2656787/2000000000) (2656787/2000000000) pt58.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-260816701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1999978053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1726319/80000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-70556157/10000000000) := imul_px (-1726319/80000000) (-70556157/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1348546823/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2788687741/10000000000) := imul_nn (1348546823/5000000000) (2788687741/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2405338973/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1573007169/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3290838251/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (831232479/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp133 rp134 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29305569646906485611/1024000000000000000) := imul_nn (14624712362627710733/512000000000000000) (29305569646906485611/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (449709/131072) (456915/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7083/2048) (3603/131072) (by norm_num) hx8
  have hc8r : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1882559501/2000000000) := cos_encl2 _ (7083/2048) (isub (-9587711277/10000000000) (-1882559501/2000000000) (imul_py (-4751024699/5000000000) (-1187307423/1250000000) pt61.1 hd8.1 (by norm_num)) (imul_nx (-85661879/10000000000) (85661879/10000000000) pt61.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1426940247/5000000000) := sin_encl2 _ (7083/2048) (iadd (-3377455997/10000000000) (-1426940247/5000000000) (imul_py (-311625693/1000000000) (-3115079561/10000000000) pt61.2 hd8.1 (by norm_num)) (imul_nx (-261199067/10000000000) (261199067/10000000000) pt61.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1882559501/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1426940247/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2449415249/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1163924807/5000000000) := imul_px (-2449415249/10000000000) (-1163924807/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-215713427/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-70578429/1000000000) := imul_px (-215713427/2500000000) (-70578429/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-11019069/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (204541181/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2427984543/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (690075621/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp135 rp136 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30965485968411905323/1024000000000000000) := imul_nn (3863270113099763093/128000000000000000) (30965485968411905323/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1323579/262144) (1338821/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (325/64) (7621/262144) (by norm_num) hx9
  have hc9r : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1923928763/5000000000) := cos_encl2 _ (325/64) (isub (3303365777/10000000000) (1923928763/5000000000) (imul_nn (3574855991/10000000000) (223522957/625000000) pt64.1 hd9.1 (by norm_num)) (imul_nx (-135745107/5000000000) (135745107/5000000000) pt64.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2307672511/2500000000) := sin_encl2 _ (325/64) (iadd (-9442579329/10000000000) (-2307672511/2500000000) (imul_py (-1867721573/2000000000) (-2333665377/2500000000) pt64.2 hd9.1 (by norm_num)) (imul_px (-12996433/1250000000) (12996433/1250000000) pt64.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1923928763/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2307672511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (47174213/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (909908313/10000000000) := imul_nn (47174213/625000000) (909908313/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-558225023/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2109124173/10000000000) := imul_px (-558225023/2500000000) (-2109124173/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (177677783/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1728073037/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (195084451/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (335313483/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp137 rp138 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16225165857788830617/512000000000000000) := imul_nn (1619408095902054263/51200000000000000) (16225165857788830617/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (287489/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (499/2048) (32001/1048576) (by norm_num) hx10
  have hc10r : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (391130353/400000000) := cos_encl2 _ (499/2048) (isub (9626488349/10000000000) (391130353/400000000) (imul_nn (9700113909/10000000000) (1940926653/2000000000) pt67.1 hd10.1 (by norm_num)) (imul_px (-1840639/250000000) (1840639/250000000) pt67.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (677164523/2500000000) := sin_encl2 _ (499/2048) (iadd (2115192301/10000000000) (677164523/2500000000) (imul_nn (120568173/500000000) (2412486933/10000000000) pt67.2 hd10.1 (by norm_num)) (imul_px (-296171159/10000000000) (296171159/10000000000) pt67.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (391130353/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (677164523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2049238789/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2157803197/10000000000) := imul_nn (2049238789/10000000000) (2157803197/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (450271579/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (597729227/10000000000) := imul_nn (450271579/10000000000) (597729227/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2759949921/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1942938117/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (64535603/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1938983159/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp139 rp140 h1 h2
  have hx11r : (8432198726792176661/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33793538079560013459/1024000000000000000) := imul_nn (8432198726792176661/256000000000000000) (33793538079560013459/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1596295/1048576) (1663097/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3183/2048) (33401/1048576) (by norm_num) hx11
  have hc11r : (-1220909/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (121114087/2500000000) := cos_encl2 _ (3183/2048) (isub (-1220909/80000000) (121114087/2500000000) (imul_nn (82939631/5000000000) (165963461/10000000000) pt70.1 hd11.1 (by norm_num)) (imul_px (-318492887/10000000000) (318492887/10000000000) pt70.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9988263579/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10003909259/10000000000) := sin_encl2 _ (3183/2048) (iadd (9988263579/10000000000) (10003909259/10000000000) (imul_nn (4996775063/5000000000) (1249827839/1250000000) pt70.2 hd11.1 (by norm_num)) (imul_px (-5286547/10000000000) (5286547/10000000000) pt70.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1220909/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (121114087/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9988263579/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (10003909259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1581793/500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (50212401/5000000000) := imul_px (-1581793/500000000) (50212401/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (997181057/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (41474969/200000000) := imul_nn (997181057/5000000000) (41474969/200000000) hp11 hs11 (by norm_num)
  have hS11 : (2728314061/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (996575259/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (10311399/39062500) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4012731609/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-685145491/5000000000) (-895228051/10000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (36260034583/10000000000) (27613001253/5000000000) hT hI11 (by norm_num)
  have e3 := icmul (-17399723/500000000) (552336411/5000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (34541749141/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (55435447277/10000000000) := iadd (34541749141/10000000000) (55435447277/10000000000) (iadd (34889743601/10000000000) (10866154891/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (37477017169/10000000000) (54862246583/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-1379376491/10000000000) (-216539379/2500000000) hM hI11 (by norm_num)
  have f3 := icmul (10968991627/5000000000) (456224659/200000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3106388347/2000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (1715181991/500000000) := isub (3106388347/2000000000) (1715181991/500000000) (isub (7668634937/2000000000) (28120811537/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (43/64) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-17260513/5000000000) (10874827/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (27395212397/10000000000) (28540368073/10000000000) hT hi11 (by norm_num)
  have hY := iadd (27360691371/10000000000) (285512429/100000000) u1 u2 (by norm_num)
  have v1 := imul_px (-435394703/10000000000) (86382247/625000000) hT hr11 (by norm_num)
  have v2 := imul_py (-71285103/1000000000) (-163600017/2500000000) hM hi11 (by norm_num)
  have hYI := isub (43801073/2000000000) (1047483491/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2309570313/10000000000) (-269165039/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1896427392961/10000000000) (-118063776493/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (4292602539/1000000000) (47309265137/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-3808966909/2000000000) (5999511151/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (4280501937/5000000000) (392430061/400000000) hwi hi11 (by norm_num)
  have hZ := iadd (-10483830671/10000000000) (3952565669/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-149666929/10000000000) (475102359/10000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-39327133667/1000000000) (-376739076597/10000000000) hw hi11 (by norm_num)
  have hZI := isub (94147352417/2500000000) (393746439029/10000000000) g3 g4 (by norm_num)
  have hPR2 : (20186704731/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (4187487631/1000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (17337408317/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (37177064707/10000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20186704731/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (17337408317/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (21/32) (43/64) (14093/1024) (3477813/16777216) (20186704731/10000000000) (17337408317/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (14093/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (14093/1024) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4884261607821916781/512000000000000000) := imul_nn (2437452060435772731/256000000000000000) (4884261607821916781/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (848757/262144) (853643/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3325/1024) (2443/262144) (by norm_num) hx2
  have hc2r : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9934180469/10000000000) := cos_encl2 _ (3325/1024) (isub (-4977117721/5000000000) (-9934180469/10000000000) (imul_py (-9944423873/10000000000) (-4971996019/5000000000) pt43.1 hd2.1 (by norm_num)) (imul_nx (-9811569/10000000000) (9811569/10000000000) pt43.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-960101007/10000000000) := sin_encl2 _ (3325/1024) (iadd (-45819879/400000000) (-960101007/10000000000) (imul_py (-1052821851/10000000000) (-1052776131/10000000000) pt43.2 hd2.1 (by norm_num)) (imul_nx (-23168781/2500000000) (23168781/2500000000) pt43.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9934180469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-960101007/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1562044889/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6168418403/10000000000) := imul_px (-1562044889/2500000000) (-6168418403/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-719017631/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-596154331/10000000000) := imul_px (-719017631/10000000000) (-596154331/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (937955111/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3831581597/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-719017631/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-596154331/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp143 rp144 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15482742984212202907/1024000000000000000) := imul_nn (3863270113098131437/256000000000000000) (15482742984212202907/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323579/524288) (1338821/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (325/128) (7621/524288) (by norm_num) hx3
  have hc3r : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1019474229/1250000000) := cos_encl2 _ (325/128) (isub (-32505557/39062500) (-1019474229/1250000000) (imul_py (-329561737/400000000) (-8238172999/10000000000) pt46.1 hd3.1 (by norm_num)) (imul_px (-82379167/10000000000) (82379167/10000000000) pt46.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893525421/5000000000) := sin_encl2 _ (325/128) (iadd (221877129/400000000) (2893525421/5000000000) (imul_nn (5666690169/10000000000) (2833644449/5000000000) pt46.2 hd3.1 (by norm_num)) (imul_nx (-14970243/1250000000) (14970243/1250000000) pt46.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1019474229/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2893525421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-994424601/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-95804357/250000000) := imul_px (-994424601/2500000000) (-95804357/250000000) hp3 hc3 (by norm_num)
  have hi3 : (130317147/500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (69156273/250000000) := imul_nn (130317147/500000000) (69156273/250000000) hp3 hs3 (by norm_num)
  have hS3 : (-5646949/250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-592683/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1887325309/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2170096589/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp145 rp146 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (976852321563757627/51200000000000000) := imul_nn (4874904120874815807/256000000000000000) (976852321563757627/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (202413/1048576) (240979/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (433/2048) (19283/1048576) (by norm_num) hx4
  have hc4r : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907959289/5000000000) := cos_encl2 _ (433/2048) (isub (9737082219/10000000000) (4907959289/5000000000) (imul_nn (9775673771/10000000000) (4888663513/5000000000) pt49.1 hd4.1 (by norm_num)) (imul_px (-602993/156250000) (602993/156250000) pt49.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1139171793/5000000000) := sin_encl2 _ (433/2048) (iadd (1918384483/10000000000) (1139171793/5000000000) (imul_nn (524546653/2500000000) (2098541457/10000000000) pt49.2 hd4.1 (by norm_num)) (imul_px (-179802129/10000000000) (179802129/10000000000) pt49.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4907959289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1139171793/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3754157221/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (241714139/625000000) := imul_nn (3754157221/10000000000) (241714139/625000000) hp4 hc4 (by norm_num)
  have hi4 : (46227381/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (897656767/10000000000) := imul_nn (46227381/625000000) (897656767/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (3528279261/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3866833541/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (525392681/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (766938339/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp147 rp148 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2268180849994631407/102400000000000000) := imul_nn (11319176838142463511/512000000000000000) (2268180849994631407/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3416199/1048576) (3460985/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1679/512) (22393/1048576) (by norm_num) hx5
  have hc5r : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1974752797/2000000000) := cos_encl2 _ (1679/512) (isub (-9934652217/10000000000) (-1974752797/2000000000) (imul_py (-4952668733/5000000000) (-618942421/625000000) pt52.1 hd5.1 (by norm_num)) (imul_nx (-29314751/10000000000) (29314751/10000000000) pt52.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534557/39062500) := sin_encl2 _ (1679/512) (iadd (-316845807/2000000000) (-4534557/39062500) (imul_py (-1372694323/10000000000) (-171547663/1250000000) pt52.2 hd5.1 (by norm_num)) (imul_nx (-26441839/1250000000) (26441839/1250000000) pt52.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1974752797/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534557/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1684621631/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-653086493/2000000000) := imul_px (-1684621631/5000000000) (-653086493/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-268638141/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-383912979/10000000000) := imul_px (-268638141/5000000000) (-383912979/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (159035999/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (150350269/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2089687123/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2683840377/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp149 rp150 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5050253239968704377/204800000000000000) := imul_nn (12601444347074341993/512000000000000000) (5050253239968704377/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6042291/1048576) (6092109/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5925/1024) (24909/1048576) (by norm_num) hx6
  have hc6r : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8903191499/10000000000) := cos_encl2 _ (5925/1024) (isub (8674165551/10000000000) (8903191499/10000000000) (imul_nn (8787438479/10000000000) (8789918571/10000000000) pt55.1 hd6.1 (by norm_num)) (imul_nx (-3539779/312500000) (3539779/312500000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2279108619/5000000000) := sin_encl2 _ (5925/1024) (iadd (-4977172969/10000000000) (-2279108619/5000000000) (imul_py (-2384183903/5000000000) (-4767022401/10000000000) pt55.2 hd6.1 (by norm_num)) (imul_px (-208805163/10000000000) (208805163/10000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8903191499/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2279108619/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (101229833/400000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1335658941/5000000000) := imul_nn (101229833/400000000) (1335658941/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-186669173/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1329890371/10000000000) := imul_px (-186669173/1250000000) (-1329890371/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (42027841/156250000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1636359479/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (596333739/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (676975003/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp151 rp152 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6855927932662270743/256000000000000000) := imul_nn (13685586078299447507/512000000000000000) (6855927932662270743/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (837227/524288) (864149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3323/2048) (13461/524288) (by norm_num) hx7
  have hc7r : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816701/10000000000) := cos_encl2 _ (3323/2048) (isub (-386897937/5000000000) (-260816701/10000000000) (imul_py (-258695777/5000000000) (-517221021/10000000000) pt58.1 hd7.1 (by norm_num)) (imul_px (-1602527/62500000) (1602527/62500000) pt58.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1999978053/2000000000) := sin_encl2 _ (3323/2048) (iadd (4985015413/5000000000) (1999978053/2000000000) (imul_nn (9983314761/10000000000) (998660633/1000000000) pt58.2 hd7.1 (by norm_num)) (imul_nx (-2656787/2000000000) (2656787/2000000000) pt58.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-260816701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1999978053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-209327561/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-68443191/10000000000) := imul_px (-209327561/10000000000) (-68443191/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (654080749/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1352587103/5000000000) := imul_nn (654080749/2500000000) (1352587103/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (2480454263/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3204275767/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (642531347/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1014781053/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp153 rp154 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29305569646906485611/1024000000000000000) := imul_nn (14624712362627710733/512000000000000000) (29305569646906485611/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (449709/131072) (456915/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7083/2048) (3603/131072) (by norm_num) hx8
  have hc8r : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1882559501/2000000000) := cos_encl2 _ (7083/2048) (isub (-9587711277/10000000000) (-1882559501/2000000000) (imul_py (-4751024699/5000000000) (-1187307423/1250000000) pt61.1 hd8.1 (by norm_num)) (imul_nx (-85661879/10000000000) (85661879/10000000000) pt61.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1426940247/5000000000) := sin_encl2 _ (7083/2048) (iadd (-3377455997/10000000000) (-1426940247/5000000000) (imul_py (-311625693/1000000000) (-3115079561/10000000000) pt61.2 hd8.1 (by norm_num)) (imul_nx (-261199067/10000000000) (261199067/10000000000) pt61.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1882559501/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1426940247/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-592777463/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-281678771/1250000000) := imul_px (-592777463/2500000000) (-281678771/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-835269123/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-42701309/625000000) := imul_px (-835269123/10000000000) (-42701309/625000000) hp8 hs8 (by norm_num)
  have hS8 : (109344411/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (950845599/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (594346903/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (843975817/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp155 rp156 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30965485968411905323/1024000000000000000) := imul_nn (3863270113099763093/128000000000000000) (30965485968411905323/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1323579/262144) (1338821/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (325/64) (7621/262144) (by norm_num) hx9
  have hc9r : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1923928763/5000000000) := cos_encl2 _ (325/64) (isub (3303365777/10000000000) (1923928763/5000000000) (imul_nn (3574855991/10000000000) (223522957/625000000) pt64.1 hd9.1 (by norm_num)) (imul_nx (-135745107/5000000000) (135745107/5000000000) pt64.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2307672511/2500000000) := sin_encl2 _ (325/64) (iadd (-9442579329/10000000000) (-2307672511/2500000000) (imul_py (-1867721573/2000000000) (-2333665377/2500000000) pt64.2 hd9.1 (by norm_num)) (imul_px (-12996433/1250000000) (12996433/1250000000) pt64.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1923928763/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2307672511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (45582137/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (8791997/100000000) := imul_nn (45582137/625000000) (8791997/100000000) hp9 hc9 (by norm_num)
  have hi9 : (-1078770829/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2037943633/10000000000) := imul_px (-1078770829/5000000000) (-2037943633/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (838658603/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1830045299/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (109922977/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (267591927/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp157 rp158 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16225165857788830617/512000000000000000) := imul_nn (1619408095902054263/51200000000000000) (16225165857788830617/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (287489/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (499/2048) (32001/1048576) (by norm_num) hx10
  have hc10r : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (391130353/400000000) := cos_encl2 _ (499/2048) (isub (9626488349/10000000000) (391130353/400000000) (imul_nn (9700113909/10000000000) (1940926653/2000000000) pt67.1 hd10.1 (by norm_num)) (imul_px (-1840639/250000000) (1840639/250000000) pt67.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (677164523/2500000000) := sin_encl2 _ (499/2048) (iadd (2115192301/10000000000) (677164523/2500000000) (imul_nn (120568173/500000000) (2412486933/10000000000) pt67.2 hd10.1 (by norm_num)) (imul_px (-296171159/10000000000) (296171159/10000000000) pt67.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (391130353/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (677164523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (988411079/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1040774923/5000000000) := imul_nn (988411079/5000000000) (1040774923/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (434359743/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (288303211/5000000000) := imul_nn (434359743/10000000000) (288303211/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2815480761/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (782319029/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (654205697/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1914566057/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1283492157/10000000000) (-879837737/10000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (1797276823/2000000000) (26349589299/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (988411079/500000000) (1040774923/500000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (13735556769/5000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (23142625011/5000000000) := iadd (13735556769/5000000000) (23142625011/5000000000) (iadd (3851445979/5000000000) (12734875781/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19337183781/5000000000) (53834092167/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-157054247/2500000000) (-2555491/125000000) hM hI10 (by norm_num)
  have f3 := icmul (434359743/1000000000) (288303211/500000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (16556371311/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (2004748469/400000000) := isub (16556371311/5000000000) (2004748469/400000000) (isub (19439403421/5000000000) (10892461831/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-21344017/312500000) (-154439231/2500000000) hM hr10 (by norm_num)
  have u2 := imul_nn (2983253977/5000000000) (3967829251/5000000000) hT hi10 (by norm_num)
  have hY := iadd (528349941/1000000000) (3658950789/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (27154277807/10000000000) (28647736309/10000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-189198983/10000000000) (-135737419/10000000000) hM hi10 (by norm_num)
  have hYI := isub (13645007613/5000000000) (7209233823/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-231/1024) (-215/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1896373682023/10000000000) (-1888966712951/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (47218627929/10000000000) (25805053711/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-197369817289/5000000000) (-93353781347/2500000000) hw hr10 (by norm_num)
  have g2 := imul_nn (2050987109/10000000000) (1487935969/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-392688647469/10000000000) (-7408785069/200000000) g1 g2 (by norm_num)
  have g3 := imul_nn (2333570749/2500000000) (2685725279/2500000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-109346124357/10000000000) (-82049109597/10000000000) hw hi10 (by norm_num)
  have hZI := isub (91383392593/10000000000) (120089025473/10000000000) g3 g4 (by norm_num)
  have hPR2 : (20539757353/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (40556506539/10000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (19455803247/10000000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (37474445991/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20539757353/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (19455803247/10000000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (43/64) (11/16) (14093/1024) (3571455/16777216) (20539757353/10000000000) (19455803247/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (21/32) ≤ σ) (h2 : σ ≤ (43/64)) (h3 : (14093/1024) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14093/1024) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-11/32) ≤ σ - 1 ∧ σ - 1 ≤ (-21/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10530895/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5322787/8388608) := rpow_mid 2 (by norm_num) rp121 rp122 h1 h2
  have hx2r : (4884261607809092151/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (4884261607809092151/512000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3414569/1048576) (3433943/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (209/64) (9687/1048576) (by norm_num) hx2
  have hc2r : (-3973843/4000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982265189/2000000000) := cos_encl2 _ (209/64) (isub (-3973843/4000000) (-1982265189/2000000000) (imul_py (-9923178447/10000000000) (-4961377499/5000000000) pt101.1 hd2.1 (by norm_num)) (imul_nx (-11429053/10000000000) (11429053/10000000000) pt101.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1328818451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1145420187/10000000000) := sin_encl2 _ (209/64) (iadd (-1328818451/10000000000) (-1145420187/10000000000) (imul_py (-309286429/2500000000) (-618546461/5000000000) pt101.2 hd2.1 (by norm_num)) (imul_nx (-18334547/2000000000) (18334547/2000000000) pt101.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3973843/4000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1982265189/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1328818451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1145420187/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1575940837/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1555310679/2500000000) := imul_px (-1575940837/2500000000) (-1555310679/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-843169401/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-718969089/10000000000) := imul_px (-843169401/10000000000) (-718969089/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (924059163/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (944689321/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-843169401/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-718969089/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (4009811/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8158479/16777216) := rpow_mid 3 (by norm_num) rp123 rp124 h1 h2
  have hx3r : (7741371492093269777/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (7741371492093269777/512000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (334663/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5259/2048) (1913/131072) (by norm_num) hx3
  have hc3r : (-8478084979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8318758011/10000000000) := cos_encl2 _ (5259/2048) (isub (-8478084979/10000000000) (-8318758011/10000000000) (imul_py (-8398868767/10000000000) (-8397974223/10000000000) pt102.1 hd3.1 (by norm_num)) (imul_px (-19804053/2500000000) (19804053/2500000000) pt102.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1060891011/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1387549163/2500000000) := sin_encl2 _ (5259/2048) (iadd (1060891011/2000000000) (1387549163/2500000000) (imul_nn (1356759203/2500000000) (1085522979/2000000000) pt102.2 hd3.1 (by norm_num)) (imul_nx (-122581757/10000000000) (122581757/10000000000) pt102.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8478084979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8318758011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1060891011/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1387549163/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-64417979/156250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-795284447/2000000000) := imul_px (-64417979/156250000) (-795284447/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (507113033/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1349483813/5000000000) := imul_nn (507113033/2000000000) (1349483813/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-106628501/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-197664951/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (423098941/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1979998537/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (1652535/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6754889/16777216) := rpow_mid 4 (by norm_num) rp125 rp126 h1 h2
  have hx4r : (9768523215624737547/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (9768523215624737547/512000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (240741/1048576) (279451/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (127/512) (19355/1048576) (by norm_num) hx4
  have hc4r : (9646969089/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4869627589/5000000000) := cos_encl2 _ (127/512) (isub (9646969089/10000000000) (4869627589/5000000000) (imul_nn (1211535803/1250000000) (9693937843/10000000000) pt103.1 hd4.1 (by norm_num)) (imul_px (-9063467/2000000000) (9063467/2000000000) pt103.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (455151663/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (164627817/625000000) := sin_encl2 _ (127/512) (iadd (455151663/2000000000) (164627817/625000000) (imul_nn (613673143/2500000000) (491022163/2000000000) pt103.2 hd4.1 (by norm_num)) (imul_px (-178934257/10000000000) (178934257/10000000000) pt103.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9646969089/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4869627589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (455151663/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (164627817/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (760171607/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1960622897/5000000000) := imul_nn (760171607/2000000000) (1960622897/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (896637503/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (33141453/312500000) := imul_nn (896637503/10000000000) (33141453/312500000) hp4 hs4 (by norm_num)
  have hS4 : (3374344031/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3723580843/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2589033267/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3040525033/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5689829/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (5834733/16777216) := rpow_mid 5 (by norm_num) rp127 rp128 h1 h2
  have hx5r : (22681808499920622531/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (22681808499920622531/1024000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1730395/524288) (1752741/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6803/2048) (11173/524288) (by norm_num) hx5
  have hc5r : (-9876297479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9797680751/10000000000) := cos_encl2 _ (6803/2048) (isub (-9876297479/10000000000) (-9797680751/10000000000) (imul_py (-9838106111/10000000000) (-9835872119/10000000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-4773921/1250000000) (4773921/1250000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2001770741/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1582047847/10000000000) := sin_encl2 _ (6803/2048) (iadd (-2001770741/10000000000) (-1582047847/10000000000) (imul_py (-1792112767/10000000000) (-1791705821/10000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-104828987/5000000000) (104828987/5000000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9876297479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9797680751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2001770741/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1582047847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-858687741/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-664557553/2000000000) := imul_px (-858687741/2500000000) (-664557553/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-696170199/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-6706701/125000000) := imul_px (-696170199/10000000000) (-6706701/125000000) hp5 hs5 (by norm_num)
  have hS5 : (-60406933/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (200396539/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (473215767/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2503988953/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (5033839/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1294191/4194304) := rpow_mid 6 (by norm_num) rp129 rp130 h1 h2
  have hx6r : (25251266199817816253/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (25251266199817816253/1024000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (380755/65536) (383853/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (11947/2048) (1549/65536) (by norm_num) hx6
  have hc6r : (4450282559/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108564119/10000000000) := cos_encl2 _ (11947/2048) (isub (4450282559/5000000000) (9108564119/10000000000) (imul_nn (9003306833/10000000000) (2251455601/2500000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-20548343/2000000000) (20548343/2000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4559717059/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4132782071/10000000000) := sin_encl2 _ (11947/2048) (iadd (-4559717059/10000000000) (-4132782071/10000000000) (imul_py (-4346856663/10000000000) (-4345642467/10000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-53215099/2500000000) (53215099/2500000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4450282559/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9108564119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4559717059/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4132782071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (333815901/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (281053107/1000000000) := imul_nn (333815901/1250000000) (281053107/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-703471277/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1240000699/10000000000) := imul_px (-703471277/5000000000) (-1240000699/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (104404811/400000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (802831037/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (242960257/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (631994127/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2269287/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4678693/16777216) := rpow_mid 7 (by norm_num) rp131 rp132 h1 h2
  have hx7r : (27423711730623363247/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (27423711730623363247/1024000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (864087/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (857/512) (13481/524288) (by norm_num) hx7
  have hc7r : (-1284262141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-772389961/10000000000) := cos_encl2 _ (857/512) (isub (-1284262141/10000000000) (-772389961/10000000000) (imul_py (-1028496051/10000000000) (-1028156051/10000000000) pt106.1 hd7.1 (by norm_num)) (imul_px (-25576609/1000000000) (25576609/1000000000) pt106.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4958617621/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4986707433/5000000000) := sin_encl2 _ (857/512) (iadd (4958617621/5000000000) (4986707433/5000000000) (imul_nn (9943680927/10000000000) (9946969181/10000000000) pt106.2 hd7.1 (by norm_num)) (imul_nx (-5289137/2000000000) (5289137/2000000000) pt106.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1284262141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-772389961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4958617621/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4986707433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-358144539/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-104473501/5000000000) := imul_px (-358144539/10000000000) (-104473501/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (134140569/500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1390652249/5000000000) := imul_nn (134140569/500000000) (1390652249/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (281496967/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1501188573/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1584365947/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (252830797/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4149121/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2143075/8388608) := rpow_mid 8 (by norm_num) rp133 rp134 h1 h2
  have hx8r : (29305569646880751793/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (29305569646880751793/1024000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (913717/262144) (928203/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7195/2048) (7243/262144) (by norm_num) hx8
  have hc8r : (-4708916043/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9213628529/10000000000) := cos_encl2 _ (7195/2048) (isub (-4708916043/5000000000) (-9213628529/10000000000) (imul_py (-372700343/400000000) (-232848801/250000000) pt107.1 hd8.1 (by norm_num)) (imul_nx (-100323511/10000000000) (100323511/10000000000) pt107.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1944211947/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3372155159/10000000000) := sin_encl2 _ (7195/2048) (iadd (-1944211947/5000000000) (-3372155159/10000000000) (imul_py (-907745627/2500000000) (-725919309/2000000000) pt107.2 hd8.1 (by norm_num)) (imul_nx (-128720693/5000000000) (128720693/5000000000) pt107.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4708916043/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9213628529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1944211947/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3372155159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-75187983/312500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-455718751/2000000000) := imul_px (-75187983/312500000) (-455718751/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-993392949/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-416978591/5000000000) := imul_px (-993392949/10000000000) (-416978591/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-3850993/250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (723783391/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (435067789/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (321133557/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3833433/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (991833/4194304) := rpow_mid 9 (by norm_num) rp135 rp136 h1 h2
  have hx9r : (7741371492096539353/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (7741371492096539353/256000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5354609/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5259/1024) (30607/1048576) (by norm_num) hx9
  have hc9r : (1920163639/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (874864249/2000000000) := cos_encl2 _ (5259/1024) (isub (1920163639/5000000000) (874864249/2000000000) (imul_nn (410644921/1000000000) (4108199313/10000000000) pt108.1 hd9.1 (by norm_num)) (imul_nx (-66530483/2500000000) (66530483/2500000000) pt108.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2309269931/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8993366429/10000000000) := sin_encl2 _ (5259/1024) (iadd (-2309269931/2500000000) (-8993366429/10000000000) (imul_py (-9117165043/10000000000) (-911328111/1000000000) pt108.2 hd9.1 (by norm_num)) (imul_px (-119914681/10000000000) (119914681/10000000000) pt108.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1920163639/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (874864249/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2309269931/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8993366429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (438738981/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1034401933/10000000000) := imul_nn (438738981/5000000000) (1034401933/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2184305309/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1027449001/5000000000) := imul_px (-2184305309/10000000000) (-1027449001/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (361719121/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (439546331/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-2241591/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (18069337/156250000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (1785725/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (231393/1048576) := rpow_mid 10 (by norm_num) rp137 rp138 h1 h2
  have hx10r : (3245033171555189923/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (3245033171555189923/102400000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (143565/524288) (175411/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (623/2048) (15923/524288) (by norm_num) hx10
  have hc10r : (9445501833/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1203980041/1250000000) := cos_encl2 _ (623/2048) (isub (9445501833/10000000000) (1203980041/1250000000) (imul_nn (4768235501/5000000000) (9540871159/10000000000) pt109.1 hd10.1 (by norm_num)) (imul_px (-90969169/10000000000) (90969169/10000000000) pt109.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2704148109/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (25664497/78125000) := sin_encl2 _ (623/2048) (iadd (2704148109/10000000000) (25664497/78125000) (imul_nn (1496955581/5000000000) (2995292563/10000000000) pt109.2 hd10.1 (by norm_num)) (imul_px (-289763053/10000000000) (289763053/10000000000) pt109.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9445501833/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1203980041/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2704148109/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (25664497/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2010711283/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1062746253/5000000000) := imul_nn (2010711283/10000000000) (1062746253/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (575645551/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (362462461/5000000000) := imul_nn (575645551/10000000000) (362462461/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (109365981/400000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (388367783/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (566679187/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (188136249/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (837479/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3477813/16777216) := rpow_mid 11 (by norm_num) rp139 rp140 h1 h2
  have hx11r : (16896769039767118681/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (846457031298139839/25600000000000000) := imul_nn (16896769039767118681/512000000000000000) (846457031298139839/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1662587/1048576) (1728901/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (207/128) (33157/1048576) (by norm_num) hx11
  have hc11r : (-779614941/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-147643911/10000000000) := cos_encl2 _ (207/128) (isub (-779614941/10000000000) (-147643911/10000000000) (imul_py (-9274907/200000000) (-231756751/5000000000) pt110.1 hd11.1 (by norm_num)) (imul_px (-315869591/10000000000) (315869591/10000000000) pt110.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (623098943/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500976327/2500000000) := sin_encl2 _ (207/128) (iadd (623098943/625000000) (2500976327/2500000000) (imul_nn (9984247171/10000000000) (399569649/400000000) pt110.2 hd11.1 (by norm_num)) (imul_nx (-14664083/10000000000) (14664083/10000000000) pt110.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-779614941/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-147643911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (623098943/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2500976327/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-161609351/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-29480141/10000000000) := imul_px (-161609351/10000000000) (-29480141/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (199063217/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2073747631/10000000000) := imul_nn (199063217/1000000000) (2073747631/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1286270087/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3854197689/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2557311357/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3955110121/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (3159691/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3284789/16777216) := rpow_mid 12 (by norm_num) rp159 rp160 h1 h2
  have hx12r : (35019789415449078859/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (877172047375479229/25600000000000000) := imul_nn (35019789415449078859/1024000000000000000) (877172047375479229/25600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1459137/524288) (1493567/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5767/2048) (17215/524288) (by norm_num) hx12
  have hc12r : (-4789702877/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9364188477/10000000000) := cos_encl2 _ (5767/2048) (isub (-4789702877/5000000000) (-9364188477/10000000000) (imul_py (-473717539/500000000) (-9469243451/10000000000) pt111.1 hd12.1 (by norm_num)) (imul_px (-52527487/5000000000) (52527487/5000000000) pt111.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1443332837/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (87764279/250000000) := sin_encl2 _ (5767/2048) (iadd (1443332837/5000000000) (87764279/250000000) (imul_nn (1598878023/5000000000) (799870197/2500000000) pt111.2 hd12.1 (by norm_num)) (imul_nx (-77772593/2500000000) (77772593/2500000000) pt111.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4789702877/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9364188477/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1443332837/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (87764279/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1875539223/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-70543151/400000000) := imul_px (-1875539223/10000000000) (-70543151/400000000) hp12 hc12 (by norm_num)
  have hi12 : (543652269/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (687330099/10000000000) := imul_nn (543652269/10000000000) (687330099/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (697000951/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (1045309457/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1550481813/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (232122011/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have e1 := imul_py (-179662563/2500000000) (-228703437/10000000000) hM hS12 (by norm_num)
  have e2 := imul_nn (42677617559/10000000000) (64014898347/10000000000) hT hI12 (by norm_num)
  have e3 := icmul (-5626617669/2500000000) (-211629453/100000000) (((12:ℕ)):ℝ) (by positivity) hr12 (by norm_num)
  have hPR : (19452496631/10000000000) ≤ PRe 12 σ t ∧ PRe 12 σ t ≤ (4262324961/1000000000) := iadd (19452496631/10000000000) (4262324961/1000000000) (iadd (41958967307/10000000000) (6378619491/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9592611721/10000000000) (28827674869/10000000000) hT hS12 (by norm_num)
  have f2 := imul_py (-797919413/5000000000) (-1017503689/10000000000) hM hI12 (by norm_num)
  have f3 := icmul (1630956807/2500000000) (2061990297/2500000000) (((12:ℕ)):ℝ) (by positivity) hi12 (by norm_num)
  have hPI : (1181077111/5000000000) ≤ PIm 12 σ t ∧ PIm 12 σ t ≤ (23899686467/10000000000) := isub (1181077111/5000000000) (23899686467/10000000000) (isub (1061011541/1000000000) (6084702739/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (21/32) ≤ σ ∧ σ ≤ (43/64) := ⟨h1, h2⟩
  have h2s : (5/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (11/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (115734857/2000000000) (10073697/156250000) hM hr12 (by norm_num)
  have u2 := imul_nn (3741060267/5000000000) (4738818847/5000000000) hT hi12 (by norm_num)
  have hY := iadd (8060794819/10000000000) (5061177151/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1616370473/625000000) (-24271597339/10000000000) hT hr12 (by norm_num)
  have v2 := imul_py (-118134861/5000000000) (-1783859/100000000) hM hi12 (by norm_num)
  have hYI := isub (-6420885417/2500000000) (-24035327617/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2309570313/10000000000) (-269165039/1250000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1903692016603/10000000000) (-1896271142959/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (43008422851/10000000000) (5924987793/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (20901397121/625000000) (178522452283/5000000000) hw hr12 (by norm_num)
  have g2 := imul_nn (1169081333/5000000000) (1628968979/5000000000) hwi hi12 (by norm_num)
  have hZ := iadd (168380258301/5000000000) (90075710631/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-4445018801/5000000000) (-948109271/1250000000) hwi hr12 (by norm_num)
  have g4 := imul_py (-8177905139/625000000) (-2061824219/200000000) hw hi12 (by norm_num)
  have hZI := isub (23550293337/2500000000) (15407701007/1250000000) g3 g4 (by norm_num)
  have hPR2 : (8364967089/5000000000) ≤ PRe2 12 σ t ∧ PRe2 12 σ t ≤ (1643798211/400000000) := PRe2_encl 12 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3758498211/2500000000) ≤ PIm2 12 σ t ∧ PIm2 12 σ t ≤ (37597440691/10000000000) := PIm2_encl 12 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8364967089/5000000000)^2 ≤ PRe2 12 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3758498211/2500000000)^2 ≤ PIm2 12 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 12 σ t (21/32) (43/64) (1765/128) (3284789/16777216) (8364967089/5000000000) (3758498211/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp12.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (43/64) ≤ σ) (h2 : σ ≤ (11/16)) (h3 : (14093/1024) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14093/1024) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-21/64) ≤ σ - 1 ∧ σ - 1 ≤ (-5/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (651091/1048576) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2632725/4194304) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (4884261607809092151/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (4884261607809092151/512000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3414569/1048576) (3433943/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (209/64) (9687/1048576) (by norm_num) hx2
  have hc2r : (-3973843/4000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982265189/2000000000) := cos_encl2 _ (209/64) (isub (-3973843/4000000) (-1982265189/2000000000) (imul_py (-9923178447/10000000000) (-4961377499/5000000000) pt101.1 hd2.1 (by norm_num)) (imul_nx (-11429053/10000000000) (11429053/10000000000) pt101.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1328818451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1145420187/10000000000) := sin_encl2 _ (209/64) (iadd (-1328818451/10000000000) (-1145420187/10000000000) (imul_py (-309286429/2500000000) (-618546461/5000000000) pt101.2 hd2.1 (by norm_num)) (imul_nx (-18334547/2000000000) (18334547/2000000000) pt101.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3973843/4000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1982265189/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1328818451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1145420187/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6235859283/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1538556843/2500000000) := imul_px (-6235859283/10000000000) (-1538556843/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-83408679/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-711224341/10000000000) := imul_px (-83408679/1000000000) (-711224341/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3764140717/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (961443157/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-83408679/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-711224341/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3941567/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (8019627/16777216) := rpow_mid 3 (by norm_num) rp143 rp144 h1 h2
  have hx3r : (7741371492093269777/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (7741371492093269777/512000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (334663/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5259/2048) (1913/131072) (by norm_num) hx3
  have hc3r : (-8478084979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8318758011/10000000000) := cos_encl2 _ (5259/2048) (isub (-8478084979/10000000000) (-8318758011/10000000000) (imul_py (-8398868767/10000000000) (-8397974223/10000000000) pt102.1 hd3.1 (by norm_num)) (imul_px (-19804053/2500000000) (19804053/2500000000) pt102.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1060891011/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1387549163/2500000000) := sin_encl2 _ (5259/2048) (iadd (1060891011/2000000000) (1387549163/2500000000) (imul_nn (1356759203/2500000000) (1085522979/2000000000) pt102.2 hd3.1 (by norm_num)) (imul_nx (-122581757/10000000000) (122581757/10000000000) pt102.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8478084979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8318758011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1060891011/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1387549163/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1013146031/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3908746487/10000000000) := imul_px (-1013146031/2500000000) (-3908746487/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (623102933/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (530606591/2000000000) := imul_nn (623102933/2500000000) (530606591/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-288443407/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-62973859/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (829162471/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (970904307/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6468499/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (6610145/16777216) := rpow_mid 4 (by norm_num) rp145 rp146 h1 h2
  have hx4r : (9768523215624737547/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (9768523215624737547/512000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (240741/1048576) (279451/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (127/512) (19355/1048576) (by norm_num) hx4
  have hc4r : (9646969089/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4869627589/5000000000) := cos_encl2 _ (127/512) (isub (9646969089/10000000000) (4869627589/5000000000) (imul_nn (1211535803/1250000000) (9693937843/10000000000) pt103.1 hd4.1 (by norm_num)) (imul_px (-9063467/2000000000) (9063467/2000000000) pt103.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (455151663/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (164627817/625000000) := sin_encl2 _ (127/512) (iadd (455151663/2000000000) (164627817/625000000) (imul_nn (613673143/2500000000) (491022163/2000000000) pt103.2 hd4.1 (by norm_num)) (imul_px (-178934257/10000000000) (178934257/10000000000) pt103.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9646969089/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4869627589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (455151663/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (164627817/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (371941387/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3837221201/10000000000) := imul_nn (371941387/1000000000) (3837221201/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (877424501/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (129725187/1250000000) := imul_nn (877424501/10000000000) (129725187/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (3430970463/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1887123671/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2535749443/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (297961011/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5548529/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2844917/8388608) := rpow_mid 5 (by norm_num) rp147 rp148 h1 h2
  have hx5r : (22681808499920622531/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (22681808499920622531/1024000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1730395/524288) (1752741/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6803/2048) (11173/524288) (by norm_num) hx5
  have hc5r : (-9876297479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9797680751/10000000000) := cos_encl2 _ (6803/2048) (isub (-9876297479/10000000000) (-9797680751/10000000000) (imul_py (-9838106111/10000000000) (-9835872119/10000000000) pt104.1 hd5.1 (by norm_num)) (imul_nx (-4773921/1250000000) (4773921/1250000000) pt104.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2001770741/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1582047847/10000000000) := sin_encl2 _ (6803/2048) (iadd (-2001770741/10000000000) (-1582047847/10000000000) (imul_py (-1792112767/10000000000) (-1791705821/10000000000) pt104.2 hd5.1 (by norm_num)) (imul_nx (-104828987/5000000000) (104828987/5000000000) pt104.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9876297479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9797680751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2001770741/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1582047847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-669890561/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3240270363/10000000000) := imul_px (-669890561/2000000000) (-3240270363/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-678881599/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-261605929/5000000000) := imul_px (-678881599/10000000000) (-261605929/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (40758829/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (533976979/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (464216961/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (614099563/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4894865/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (1258461/4194304) := rpow_mid 6 (by norm_num) rp149 rp150 h1 h2
  have hx6r : (25251266199817816253/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (25251266199817816253/1024000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (380755/65536) (383853/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (11947/2048) (1549/65536) (by norm_num) hx6
  have hc6r : (4450282559/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108564119/10000000000) := cos_encl2 _ (11947/2048) (isub (4450282559/5000000000) (9108564119/10000000000) (imul_nn (9003306833/10000000000) (2251455601/2500000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-20548343/2000000000) (20548343/2000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4559717059/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4132782071/10000000000) := sin_encl2 _ (11947/2048) (iadd (-4559717059/10000000000) (-4132782071/10000000000) (imul_py (-4346856663/10000000000) (-4345642467/10000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-53215099/2500000000) (53215099/2500000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4450282559/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9108564119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4559717059/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4132782071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2596799413/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2732937983/10000000000) := imul_nn (2596799413/10000000000) (2732937983/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1368099711/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-241153363/2000000000) := imul_px (-1368099711/10000000000) (-241153363/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2678317071/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1633457481/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (488768133/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1250631437/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (137583/524288) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4538579/16777216) := rpow_mid 7 (by norm_num) rp151 rp152 h1 h2
  have hx7r : (27423711730623363247/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (27423711730623363247/1024000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (864087/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (857/512) (13481/524288) (by norm_num) hx7
  have hc7r : (-1284262141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-772389961/10000000000) := cos_encl2 _ (857/512) (isub (-1284262141/10000000000) (-772389961/10000000000) (imul_py (-1028496051/10000000000) (-1028156051/10000000000) pt106.1 hd7.1 (by norm_num)) (imul_px (-25576609/1000000000) (25576609/1000000000) pt106.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4958617621/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4986707433/5000000000) := sin_encl2 _ (857/512) (iadd (4958617621/5000000000) (4986707433/5000000000) (imul_nn (9943680927/10000000000) (9946969181/10000000000) pt106.2 hd7.1 (by norm_num)) (imul_nx (-5289137/2000000000) (5289137/2000000000) pt106.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1284262141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-772389961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4958617621/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4986707433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-69483819/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-40537921/2000000000) := imul_px (-69483819/2000000000) (-40537921/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (520493689/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2698012071/10000000000) := imul_nn (520493689/2000000000) (2698012071/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (291362247/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3064225357/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1545618289/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (987160877/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (4016477/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2074563/8388608) := rpow_mid 8 (by norm_num) rp153 rp154 h1 h2
  have hx8r : (29305569646880751793/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (29305569646880751793/1024000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (913717/262144) (928203/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7195/2048) (7243/262144) (by norm_num) hx8
  have hc8r : (-4708916043/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9213628529/10000000000) := cos_encl2 _ (7195/2048) (isub (-4708916043/5000000000) (-9213628529/10000000000) (imul_py (-372700343/400000000) (-232848801/250000000) pt107.1 hd8.1 (by norm_num)) (imul_nx (-100323511/10000000000) (100323511/10000000000) pt107.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1944211947/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3372155159/10000000000) := sin_encl2 _ (7195/2048) (iadd (-1944211947/5000000000) (-3372155159/10000000000) (imul_py (-907745627/2500000000) (-725919309/2000000000) pt107.2 hd8.1 (by norm_num)) (imul_nx (-128720693/5000000000) (128720693/5000000000) pt107.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4708916043/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9213628529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1944211947/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3372155159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-582274377/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2205748979/10000000000) := imul_px (-582274377/2500000000) (-2205748979/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-480817577/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-403648127/5000000000) := imul_px (-480817577/5000000000) (-403648127/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (450117/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (429238189/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (133100089/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1570673627/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3704059/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1916719/8388608) := rpow_mid 9 (by norm_num) rp155 rp156 h1 h2
  have hx9r : (7741371492096539353/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (7741371492096539353/256000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5354609/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5259/1024) (30607/1048576) (by norm_num) hx9
  have hc9r : (1920163639/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (874864249/2000000000) := cos_encl2 _ (5259/1024) (isub (1920163639/5000000000) (874864249/2000000000) (imul_nn (410644921/1000000000) (4108199313/10000000000) pt108.1 hd9.1 (by norm_num)) (imul_nx (-66530483/2500000000) (66530483/2500000000) pt108.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2309269931/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8993366429/10000000000) := sin_encl2 _ (5259/1024) (iadd (-2309269931/2500000000) (-8993366429/10000000000) (imul_py (-9117165043/10000000000) (-911328111/1000000000) pt108.2 hd9.1 (by norm_num)) (imul_px (-119914681/10000000000) (119914681/10000000000) pt108.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1920163639/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (874864249/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2309269931/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8993366429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (10598301/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (999491769/10000000000) := imul_nn (10598301/125000000) (999491769/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2110586907/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-992773767/5000000000) := imul_px (-2110586907/10000000000) (-992773767/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (212416137/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1857968147/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (19014517/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (28894993/250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3445241/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (3571455/16777216) := rpow_mid 10 (by norm_num) rp157 rp158 h1 h2
  have hx10r : (3245033171555189923/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (3245033171555189923/102400000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (143565/524288) (175411/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (623/2048) (15923/524288) (by norm_num) hx10
  have hc10r : (9445501833/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1203980041/1250000000) := cos_encl2 _ (623/2048) (isub (9445501833/10000000000) (1203980041/1250000000) (imul_nn (4768235501/5000000000) (9540871159/10000000000) pt109.1 hd10.1 (by norm_num)) (imul_px (-90969169/10000000000) (90969169/10000000000) pt109.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2704148109/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (25664497/78125000) := sin_encl2 _ (623/2048) (iadd (2704148109/10000000000) (25664497/78125000) (imul_nn (1496955581/5000000000) (2995292563/10000000000) pt109.2 hd10.1 (by norm_num)) (imul_px (-289763053/10000000000) (289763053/10000000000) pt109.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9445501833/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1203980041/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2704148109/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (25664497/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1939656149/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (512595241/2500000000) := imul_nn (1939656149/10000000000) (512595241/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (138825803/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (349653611/5000000000) := imul_nn (138825803/2500000000) (349653611/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2789320697/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3908349111/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (574317729/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (927553471/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1613363/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3349921/16777216) := rpow_mid 11 (by norm_num) rp161 rp162 h1 h2
  have hx11r : (16896769039767118681/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (846457031298139839/25600000000000000) := imul_nn (16896769039767118681/512000000000000000) (846457031298139839/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1662587/1048576) (1728901/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (207/128) (33157/1048576) (by norm_num) hx11
  have hc11r : (-779614941/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-147643911/10000000000) := cos_encl2 _ (207/128) (isub (-779614941/10000000000) (-147643911/10000000000) (imul_py (-9274907/200000000) (-231756751/5000000000) pt110.1 hd11.1 (by norm_num)) (imul_px (-315869591/10000000000) (315869591/10000000000) pt110.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (623098943/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500976327/2500000000) := sin_encl2 _ (207/128) (iadd (623098943/625000000) (2500976327/2500000000) (imul_nn (9984247171/10000000000) (399569649/400000000) pt110.2 hd11.1 (by norm_num)) (imul_nx (-14664083/10000000000) (14664083/10000000000) pt110.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-779614941/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-147643911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (623098943/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2500976327/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-155666379/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-28396037/10000000000) := imul_px (-155666379/10000000000) (-28396037/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (38348571/200000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1997488289/10000000000) := imul_nn (38348571/200000000) (1997488289/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1316827159/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1939976537/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2491746279/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3852595231/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1273109603/10000000000) (-411508487/5000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (34293144833/10000000000) (13280919107/2500000000) hT hI11 (by norm_num)
  have e3 := icmul (-1712330169/10000000000) (-312356407/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (31307705061/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (51988303047/10000000000) := iadd (31307705061/10000000000) (51988303047/10000000000) (iadd (3302003523/1000000000) (26150329727/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (36246181937/10000000000) (10700183087/2000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-1264132811/10000000000) (-97333839/1250000000) hM hI11 (by norm_num)
  have f3 := icmul (421834281/200000000) (21972371179/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (1505248147/1000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (8418333549/2500000000) := isub (1505248147/1000000000) (8418333549/2500000000) (isub (37024852649/10000000000) (27382524123/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (43/64) ≤ σ ∧ σ ≤ (11/16) := ⟨h1, h2⟩
  have h2s : (11/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (8873761/10000000000) (51078031/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (26388984917/10000000000) (27543490861/10000000000) hT hi11 (by norm_num)
  have hY := iadd (13198929339/5000000000) (6898642223/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-214649343/1000000000) (-78161201/2000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-131085169/2000000000) (-599196421/10000000000) hM hi11 (by norm_num)
  have hYI := isub (-1547297009/10000000000) (826937/31250000) v1 v2 (by norm_num)
  have hm := imul_py (-231/1024) (-215/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-380727661133/2000000000) (-948108716011/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2956829071/625000000) (5295/1024) hT h2s (by norm_num)
  have g1 := imul_nx (1076901207/2000000000) (29633248197/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (1814242713/2000000000) (10328809073/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (36139299/25000000) (3996205727/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-201233759/2500000000) (-33584891/2500000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-190124761103/5000000000) (-90896536029/2500000000) hw hi11 (by norm_num)
  have hZI := isub (9069530227/250000000) (190057591321/5000000000) g3 g4 (by norm_num)
  have hPR2 : (8809966821/5000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (39092116567/10000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (17668514043/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (4665830397/1250000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8809966821/5000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (17668514043/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (43/64) (11/16) (1765/128) (3349921/16777216) (8809966821/5000000000) (17668514043/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

end RB2_H_c21
end EM

#print axioms EM.RB2_H_c21.tile0
#print axioms EM.RB2_H_c21.tile1
#print axioms EM.RB2_H_c21.tile2
#print axioms EM.RB2_H_c21.tile3
#print axioms EM.RB2_H_c21.tile4
#print axioms EM.RB2_H_c21.tile5
#print axioms EM.RB2_H_c21.tile6
#print axioms EM.RB2_H_c21.tile7
#print axioms EM.RB2_H_c21.tile8
#print axioms EM.RB2_H_c21.tile9
