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
namespace RB2_H_c22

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

theorem pt0 : ((-1995193219/2000000000) ≤ Real.cos (411/128) ∧ Real.cos (411/128) ≤ (-4987983047/5000000000)) ∧ ((-692892833/10000000000) ≤ Real.sin (411/128) ∧ Real.sin (411/128) ≤ (-21652901/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (23/32) 23 32 (10194231/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (10417461/16777216) :=
  rpow_hi 2 (by norm_num) (11/16) 22 32 (10417461/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-1974005903/2500000000) ≤ Real.cos (5081/2048) ∧ Real.cos (5081/2048) ≤ (-7896023611/10000000000)) ∧ ((6136188647/10000000000) ≤ Real.sin (5081/2048) ∧ Real.sin (5081/2048) ≤ (767023581/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (23/32) 23 32 (3808543/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (7883139/16777216) :=
  rpow_hi 3 (by norm_num) (11/16) 22 32 (7883139/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1980935659/2000000000) ≤ Real.cos (283/2048) ∧ Real.cos (283/2048) ≤ (1238084787/1250000000)) ∧ ((1377442509/10000000000) ≤ Real.sin (283/2048) ∧ Real.sin (283/2048) ≤ (137744251/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (23/32) 23 32 (6194255/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (808563/2097152) :=
  rpow_hi 4 (by norm_num) (11/16) 22 32 (808563/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-1997218791/2000000000) ≤ Real.cos (3271/1024) ∧ Real.cos (3271/1024) ≤ (-4993046977/5000000000)) ∧ ((-527188333/10000000000) ≤ Real.sin (3271/1024) ∧ Real.sin (3271/1024) ≤ (-131797083/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (23/32) 23 32 (5276367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2774267/8388608) :=
  rpow_hi 5 (by norm_num) (11/16) 22 32 (2774267/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((32430541/39062500) ≤ Real.cos (11657/2048) ∧ Real.cos (11657/2048) ≤ (8302218497/10000000000)) ∧ ((-2787165587/5000000000) ≤ Real.sin (11657/2048) ∧ Real.sin (11657/2048) ≤ (-5574331173/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (23/32) 23 32 (4628321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2447435/8388608) :=
  rpow_hi 6 (by norm_num) (11/16) 22 32 (2447435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((126887447/2500000000) ≤ Real.cos (3113/2048) ∧ Real.cos (3113/2048) ≤ (507549789/10000000000)) ∧ ((4993555677/5000000000) ≤ Real.sin (3113/2048) ∧ Real.sin (3113/2048) ≤ (1997422271/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (23/32) 23 32 (4142909/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (4402661/16777216) :=
  rpow_hi 7 (by norm_num) (11/16) 22 32 (4402661/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4892715741/5000000000) ≤ Real.cos (6859/2048) ∧ Real.cos (6859/2048) ≤ (-9785431481/10000000000)) ∧ ((-2060420037/10000000000) ≤ Real.sin (6859/2048) ∧ Real.sin (6859/2048) ≤ (-515105009/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (23/32) 23 32 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 8 (by norm_num) (11/16) 22 32 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((98777511/400000000) ≤ Real.cos (5081/1024) ∧ Real.cos (5081/1024) ≤ (154339861/625000000)) ∧ ((-9690298091/10000000000) ≤ Real.sin (5081/1024) ∧ Real.sin (5081/1024) ≤ (-969029809/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (23/32) 23 32 (3458261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (14469/65536) :=
  rpow_hi 9 (by norm_num) (11/16) 22 32 (14469/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((4962793333/5000000000) ≤ Real.cos (125/1024) ∧ Real.cos (125/1024) ≤ (9925586667/10000000000)) ∧ ((1217673733/10000000000) ≤ Real.sin (125/1024) ∧ Real.sin (125/1024) ≤ (608836867/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (23/32) 23 32 (3206045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (1722623/8388608) :=
  rpow_hi 10 (by norm_num) (11/16) 22 32 (1722623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-2490455171/2500000000) ≤ Real.cos (6613/2048) ∧ Real.cos (6613/2048) ≤ (-9961820683/10000000000)) ∧ ((-87299981/1000000000) ≤ Real.sin (6613/2048) ∧ Real.sin (6613/2048) ≤ (-872999809/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt28 : ((-1614476137/2000000000) ≤ Real.cos (5141/2048) ∧ Real.cos (5141/2048) ≤ (-2018095171/2500000000)) ∧ ((5902259743/10000000000) ≤ Real.sin (5141/2048) ∧ Real.sin (5141/2048) ≤ (184445617/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt29 : ((1230950657/1250000000) ≤ Real.cos (179/1024) ∧ Real.cos (179/1024) ≤ (9847605257/10000000000)) ∧ ((54348689/312500000) ≤ Real.sin (179/1024) ∧ Real.sin (179/1024) ≤ (1739158049/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt30 : ((-9954696433/10000000000) ≤ Real.cos (6629/2048) ∧ Real.cos (6629/2048) ≤ (-622168527/625000000)) ∧ ((-9507991/100000000) ≤ Real.sin (6629/2048) ∧ Real.sin (6629/2048) ≤ (-950799099/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt31 : ((171136561/200000000) ≤ Real.cos (5877/1024) ∧ Real.cos (5877/1024) ≤ (8556828051/10000000000)) ∧ ((-64687583/125000000) ≤ Real.sin (5877/1024) ∧ Real.sin (5877/1024) ≤ (-5175006639/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt32 : ((-4927357/10000000000) ≤ Real.cos (1609/1024) ∧ Real.cos (1609/1024) ≤ (-1231839/2500000000)) ∧ ((4999999393/5000000000) ≤ Real.sin (1609/1024) ∧ Real.sin (1609/1024) ≤ (9999998787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt33 : ((-9658179309/10000000000) ≤ Real.cos (6971/2048) ∧ Real.cos (6971/2048) ≤ (-2414544827/2500000000)) ∧ ((-1296106907/5000000000) ≤ Real.sin (6971/2048) ∧ Real.sin (6971/2048) ≤ (-2592213813/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt34 : ((1514006381/5000000000) ≤ Real.cos (10281/2048) ∧ Real.cos (10281/2048) ≤ (3028012763/10000000000)) ∧ ((-595658573/625000000) ≤ Real.sin (10281/2048) ∧ Real.sin (10281/2048) ≤ (-9530537167/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt35 : ((4916858849/5000000000) ≤ Real.cos (187/1024) ∧ Real.cos (187/1024) ≤ (9833717699/10000000000)) ∧ ((1816038607/10000000000) ≤ Real.sin (187/1024) ∧ Real.sin (187/1024) ≤ (113502413/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt36 : ((-2492372747/2500000000) ≤ Real.cos (3297/1024) ∧ Real.cos (3297/1024) ≤ (-9969490987/10000000000)) ∧ ((-195136083/2500000000) ≤ Real.sin (3297/1024) ∧ Real.sin (3297/1024) ≤ (-780544331/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 2 (by norm_num) (3/4) 24 32 (4987895/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((2:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2548559/4194304) :=
  rpow_hi 2 (by norm_num) (23/32) 23 32 (2548559/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((-7985058837/10000000000) ≤ Real.cos (5111/2048) ∧ Real.cos (5111/2048) ≤ (-1996264709/2500000000)) ∧ ((3009935023/5000000000) ≤ Real.sin (5111/2048) ∧ Real.sin (5111/2048) ≤ (6019870047/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 3 (by norm_num) (3/4) 24 32 (7360017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((3:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (7617091/16777216) :=
  rpow_hi 3 (by norm_num) (23/32) 23 32 (7617091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((4939088919/5000000000) ≤ Real.cos (5/32) ∧ Real.cos (5/32) ≤ (9878177839/10000000000)) ∧ ((1556149927/10000000000) ≤ Real.sin (5/32) ∧ Real.sin (5/32) ≤ (194518741/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 4 (by norm_num) (3/4) 24 32 (5931639/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((4:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1548565/4194304) :=
  rpow_hi 4 (by norm_num) (23/32) 23 32 (1548565/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-124655799/125000000) ≤ Real.cos (3293/1024) ∧ Real.cos (3293/1024) ≤ (-9972463919/10000000000)) ∧ ((-46349697/625000000) ≤ Real.sin (3293/1024) ∧ Real.sin (3293/1024) ≤ (-741595151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 5 (by norm_num) (3/4) 24 32 (5017555/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((5:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1319093/4194304) :=
  rpow_hi 5 (by norm_num) (23/32) 23 32 (1319093/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((4215287377/5000000000) ≤ Real.cos (11705/2048) ∧ Real.cos (11705/2048) ≤ (1686114951/2000000000)) ∧ ((-5378234777/10000000000) ≤ Real.sin (11705/2048) ∧ Real.sin (11705/2048) ≤ (-672279347/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 6 (by norm_num) (3/4) 24 32 (4376291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((6:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2314163/8388608) :=
  rpow_hi 6 (by norm_num) (23/32) 23 32 (2314163/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((253834439/10000000000) ≤ Real.cos (3165/2048) ∧ Real.cos (3165/2048) ≤ (6345861/250000000)) ∧ ((2499194471/2500000000) ≤ Real.sin (3165/2048) ∧ Real.sin (3165/2048) ≤ (1999355577/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 7 (by norm_num) (3/4) 24 32 (3898487/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((7:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (2071457/8388608) :=
  rpow_hi 7 (by norm_num) (23/32) 23 32 (2071457/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9725440931/10000000000) ≤ Real.cos (6915/2048) ∧ Real.cos (6915/2048) ≤ (-972544093/1000000000)) ∧ ((-581796717/2500000000) ≤ Real.sin (6915/2048) ∧ Real.sin (6915/2048) ≤ (-2327186867/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 8 (by norm_num) (3/4) 24 32 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((8:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 8 (by norm_num) (23/32) 23 32 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((110089317/400000000) ≤ Real.cos (5111/1024) ∧ Real.cos (5111/1024) ≤ (1376116463/5000000000)) ∧ ((-4806901651/5000000000) ≤ Real.sin (5111/1024) ∧ Real.sin (5111/1024) ≤ (-9613803301/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 9 (by norm_num) (3/4) 24 32 (1614387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((9:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1729133/8388608) :=
  rpow_hi 9 (by norm_num) (23/32) 23 32 (1729133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((617761323/625000000) ≤ Real.cos (39/256) ∧ Real.cos (39/256) ≤ (9884181169/10000000000)) ∧ ((1517551521/10000000000) ≤ Real.sin (39/256) ∧ Real.sin (39/256) ≤ (758775761/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 10 (by norm_num) (3/4) 24 32 (2983455/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((10:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (1603025/8388608) :=
  rpow_hi 10 (by norm_num) (23/32) 23 32 (1603025/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((1115791201/10000000000) ≤ Real.cos (747/512) ∧ Real.cos (747/512) ≤ (557895601/5000000000)) ∧ ((4968777767/5000000000) ≤ Real.sin (747/512) ∧ Real.sin (747/512) ≤ (1987511107/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-((3/4):ℝ)) :=
  rpow_lo 11 (by norm_num) (3/4) 24 32 (1388817/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((11:ℕ)):ℝ)^(-((23/32):ℝ)) ≤ (187111/1048576) :=
  rpow_hi 11 (by norm_num) (23/32) 23 32 (187111/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-9944423873/10000000000) ≤ Real.cos (3325/1024) ∧ Real.cos (3325/1024) ≤ (-155381623/156250000)) ∧ ((-1052821851/10000000000) ≤ Real.sin (3325/1024) ∧ Real.sin (3325/1024) ≤ (-21056437/200000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-329561737/400000000) ≤ Real.cos (325/128) ∧ Real.cos (325/128) ≤ (-257470107/312500000)) ∧ ((5667288897/10000000000) ≤ Real.sin (325/128) ∧ Real.sin (325/128) ≤ (2833644449/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((391093081/400000000) ≤ Real.cos (433/2048) ∧ Real.cos (433/2048) ≤ (4888663513/5000000000)) ∧ ((131158841/625000000) ≤ Real.sin (433/2048) ∧ Real.sin (433/2048) ≤ (2098541457/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-4952668733/5000000000) ≤ Real.cos (1679/512) ∧ Real.cos (1679/512) ≤ (-1981067493/2000000000)) ∧ ((-1372694323/10000000000) ≤ Real.sin (1679/512) ∧ Real.sin (1679/512) ≤ (-686347161/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((878991857/1000000000) ≤ Real.cos (5925/1024) ∧ Real.cos (5925/1024) ≤ (8789918571/10000000000)) ∧ ((-2384183903/5000000000) ≤ Real.sin (5925/1024) ∧ Real.sin (5925/1024) ≤ (-953673561/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-258695777/5000000000) ≤ Real.cos (3323/2048) ∧ Real.cos (3323/2048) ≤ (-517391553/10000000000)) ∧ ((9986606329/10000000000) ≤ Real.sin (3323/2048) ∧ Real.sin (3323/2048) ≤ (998660633/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-4751024699/5000000000) ≤ Real.cos (7083/2048) ∧ Real.cos (7083/2048) ≤ (-9502049397/10000000000)) ∧ ((-311625693/1000000000) ≤ Real.sin (7083/2048) ∧ Real.sin (7083/2048) ≤ (-3116256929/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((3576367311/10000000000) ≤ Real.cos (325/64) ∧ Real.cos (325/64) ≤ (223522957/625000000)) ∧ ((-1867721573/2000000000) ≤ Real.sin (325/64) ∧ Real.sin (325/64) ≤ (-1167325983/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((606539579/625000000) ≤ Real.cos (499/2048) ∧ Real.cos (499/2048) ≤ (1940926653/2000000000)) ∧ ((603121733/2500000000) ≤ Real.sin (499/2048) ∧ Real.sin (499/2048) ≤ (2412486933/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((8298173/500000000) ≤ Real.cos (3183/2048) ∧ Real.cos (3183/2048) ≤ (165963461/10000000000)) ∧ ((9998622711/10000000000) ≤ Real.sin (3183/2048) ∧ Real.sin (3183/2048) ≤ (1249827839/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (23/32) 23 32 (2993771/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((11:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3226731/16777216) :=
  rpow_hi 11 (by norm_num) (11/16) 22 32 (3226731/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-9923178447/10000000000) ≤ Real.cos (209/64) ∧ Real.cos (209/64) ≤ (-4961589223/5000000000)) ∧ ((-309286429/2500000000) ≤ Real.sin (209/64) ∧ Real.sin (209/64) ≤ (-247429143/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-8398868767/10000000000) ≤ Real.cos (5259/2048) ∧ Real.cos (5259/2048) ≤ (-4199434383/5000000000)) ∧ ((2713807447/5000000000) ≤ Real.sin (5259/2048) ∧ Real.sin (5259/2048) ≤ (1085522979/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt80 : ((4846968921/5000000000) ≤ Real.cos (127/512) ∧ Real.cos (127/512) ≤ (9693937843/10000000000)) ∧ ((1227555407/5000000000) ≤ Real.sin (127/512) ∧ Real.sin (127/512) ≤ (491022163/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt81 : ((-9838106111/10000000000) ≤ Real.cos (6803/2048) ∧ Real.cos (6803/2048) ≤ (-983810611/1000000000)) ∧ ((-1792112767/10000000000) ≤ Real.sin (6803/2048) ∧ Real.sin (6803/2048) ≤ (-896056383/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt82 : ((9005822403/10000000000) ≤ Real.cos (11947/2048) ∧ Real.cos (11947/2048) ≤ (2251455601/2500000000)) ∧ ((-4346856663/10000000000) ≤ Real.sin (11947/2048) ∧ Real.sin (11947/2048) ≤ (-2173428331/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt83 : ((-1028496051/10000000000) ≤ Real.cos (857/512) ∧ Real.cos (857/512) ≤ (-20569921/200000000)) ∧ ((497348459/500000000) ≤ Real.sin (857/512) ∧ Real.sin (857/512) ≤ (9946969181/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt84 : ((-372700343/400000000) ≤ Real.cos (7195/2048) ∧ Real.cos (7195/2048) ≤ (-4658754287/5000000000)) ∧ ((-907745627/2500000000) ≤ Real.sin (7195/2048) ∧ Real.sin (7195/2048) ≤ (-3630982507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt85 : ((256762457/625000000) ≤ Real.cos (5259/1024) ∧ Real.cos (5259/1024) ≤ (4108199313/10000000000)) ∧ ((-9117165043/10000000000) ≤ Real.sin (5259/1024) ∧ Real.sin (5259/1024) ≤ (-4558582521/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt86 : ((4770435579/5000000000) ≤ Real.cos (623/2048) ∧ Real.cos (623/2048) ≤ (9540871159/10000000000)) ∧ ((1497646281/5000000000) ≤ Real.sin (623/2048) ∧ Real.sin (623/2048) ≤ (2995292563/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt87 : ((-9274907/200000000) ≤ Real.cos (207/128) ∧ Real.cos (207/128) ≤ (-463745349/10000000000)) ∧ ((1248655153/1250000000) ≤ Real.sin (207/128) ∧ Real.sin (207/128) ≤ (399569649/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt88 : ((-473717539/500000000) ≤ Real.cos (5767/2048) ∧ Real.cos (5767/2048) ≤ (-9474350779/10000000000)) ∧ ((3199480787/10000000000) ≤ Real.sin (5767/2048) ∧ Real.sin (5767/2048) ≤ (799870197/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (23/32) 23 32 (703069/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((12:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (3039367/16777216) :=
  rpow_hi 12 (by norm_num) (11/16) 22 32 (3039367/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((-3565576291/5000000000) ≤ Real.cos (8025/2048) ∧ Real.cos (8025/2048) ≤ (-7131152581/10000000000)) ∧ ((-1752617023/2500000000) ≤ Real.sin (8025/2048) ∧ Real.sin (8025/2048) ≤ (-7010468091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-((23/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (23/32) 23 32 (1327525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((13:ℕ)):ℝ)^(-((11/16):ℝ)) ≤ (2876631/16777216) :=
  rpow_hi 13 (by norm_num) (11/16) 22 32 (2876631/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-2129022723/2500000000) ≤ Real.cos (663/256) ∧ Real.cos (663/256) ≤ (-8516090891/10000000000)) ∧ ((131044353/250000000) ≤ Real.sin (663/256) ∧ Real.sin (663/256) ≤ (5241774121/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((9623190511/10000000000) ≤ Real.cos (141/512) ∧ Real.cos (141/512) ≤ (601449407/625000000)) ∧ ((543845727/2000000000) ≤ Real.sin (141/512) ∧ Real.sin (141/512) ≤ (679807159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-9776282443/10000000000) ≤ Real.cos (1717/512) ∧ Real.cos (1717/512) ≤ (-4888141221/5000000000)) ∧ ((-525850597/2500000000) ≤ Real.sin (1717/512) ∧ Real.sin (1717/512) ≤ (-2103402387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((9155010773/10000000000) ≤ Real.cos (3005/512) ∧ Real.cos (3005/512) ≤ (4577505387/5000000000)) ∧ ((-4023155197/10000000000) ≤ Real.sin (3005/512) ∧ Real.sin (3005/512) ≤ (-1005788799/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-1411332377/10000000000) ≤ Real.cos (3507/2048) ∧ Real.cos (3507/2048) ≤ (-176416547/1250000000)) ∧ ((4949953053/5000000000) ≤ Real.sin (3507/2048) ∧ Real.sin (3507/2048) ≤ (9899906107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-9158827981/10000000000) ≤ Real.cos (455/128) ∧ Real.cos (455/128) ≤ (-457941399/500000000)) ∧ ((-2007228813/5000000000) ≤ Real.sin (455/128) ∧ Real.sin (455/128) ≤ (-32115661/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((4500400959/10000000000) ≤ Real.cos (10607/2048) ∧ Real.cos (10607/2048) ≤ (14063753/31250000)) ∧ ((-4465041747/5000000000) ≤ Real.sin (10607/2048) ∧ Real.sin (10607/2048) ≤ (-8930083493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((9174869/9765625) ≤ Real.cos (179/512) ∧ Real.cos (179/512) ≤ (9395065857/10000000000)) ∧ ((856327097/2500000000) ≤ Real.sin (179/512) ∧ Real.sin (179/512) ≤ (3425308389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-468085831/5000000000) ≤ Real.cos (3409/2048) ∧ Real.cos (3409/2048) ≤ (-936171661/10000000000)) ∧ ((4978041347/5000000000) ≤ Real.sin (3409/2048) ∧ Real.sin (3409/2048) ≤ (1991216539/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-1923844259/2000000000) ≤ Real.cos (5867/2048) ∧ Real.cos (5867/2048) ≤ (-4809610647/5000000000)) ∧ ((2733236487/10000000000) ≤ Real.sin (5867/2048) ∧ Real.sin (5867/2048) ≤ (341654561/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-6766112533/10000000000) ≤ Real.cos (8129/2048) ∧ Real.cos (8129/2048) ≤ (-1691528133/2500000000)) ∧ ((-3681702093/5000000000) ≤ Real.sin (8129/2048) ∧ Real.sin (8129/2048) ≤ (-1472680837/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((2756926837/10000000000) ≤ Real.cos (10223/2048) ∧ Real.cos (10223/2048) ≤ (1378463419/5000000000)) ∧ ((-2403114573/2500000000) ≤ Real.sin (10223/2048) ∧ Real.sin (10223/2048) ≤ (-9612458291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((4714063503/5000000000) ≤ Real.cos (3043/512) ∧ Real.cos (3043/512) ≤ (9428127007/10000000000)) ∧ ((-3333229839/10000000000) ≤ Real.sin (3043/512) ∧ Real.sin (3043/512) ≤ (-1666614919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((68169273/80000000) ≤ Real.cos (141/256) ∧ Real.cos (141/256) ≤ (4260579563/5000000000)) ∧ ((5233531041/10000000000) ≤ Real.sin (141/256) ∧ Real.sin (141/256) ≤ (2616765521/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 65 128 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 64 128 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((1830397721/10000000000) ≤ Real.cos (355/256) ∧ Real.cos (355/256) ≤ (915198861/5000000000)) ∧ ((9831055089/10000000000) ≤ Real.sin (355/256) ∧ Real.sin (355/256) ≤ (983105509/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 65 128 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 64 128 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 66 128 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 65 128 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt173 : ((-4946088211/5000000000) ≤ Real.cos (6735/2048) ∧ Real.cos (6735/2048) ≤ (-9892176421/10000000000)) ∧ ((-5720817/39062500) ≤ Real.sin (6735/2048) ∧ Real.sin (6735/2048) ≤ (-1464529151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt174 : ((-4294729493/5000000000) ≤ Real.cos (5333/2048) ∧ Real.cos (5333/2048) ≤ (-1717891797/2000000000)) ∧ ((2560331733/5000000000) ≤ Real.sin (5333/2048) ∧ Real.sin (5333/2048) ≤ (5120663467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt175 : ((1196562007/1250000000) ≤ Real.cos (601/2048) ∧ Real.cos (601/2048) ≤ (9572496057/10000000000)) ∧ ((180789493/625000000) ≤ Real.sin (601/2048) ∧ Real.sin (601/2048) ≤ (2892631889/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt176 : ((-486441973/500000000) ≤ Real.cos (27/8) ∧ Real.cos (27/8) ≤ (-9728839459/10000000000)) ∧ ((-3700701/16000000) ≤ Real.sin (27/8) ∧ Real.sin (27/8) ≤ (-578234531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt177 : ((9246780457/10000000000) ≤ Real.cos (3017/512) ∧ Real.cos (3017/512) ≤ (4623390229/5000000000)) ∧ ((-1903749667/5000000000) ≤ Real.sin (3017/512) ∧ Real.sin (3017/512) ≤ (-3807499333/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt178 : ((-831107633/5000000000) ≤ Real.cos (3559/2048) ∧ Real.cos (3559/2048) ≤ (-332443053/2000000000)) ∧ ((4930442181/5000000000) ≤ Real.sin (3559/2048) ∧ Real.sin (3559/2048) ≤ (9860884363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt179 : ((-9045647607/10000000000) ≤ Real.cos (917/256) ∧ Real.cos (917/256) ≤ (-4522823803/5000000000)) ∧ ((-85267249/200000000) ≤ Real.sin (917/256) ∧ Real.sin (917/256) ≤ (-4263362449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt180 : ((95201117/200000000) ≤ Real.cos (10667/2048) ∧ Real.cos (10667/2048) ≤ (4760055851/10000000000)) ∧ ((-1099302821/1250000000) ≤ Real.sin (10667/2048) ∧ Real.sin (10667/2048) ≤ (-8794422567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt181 : ((2321770241/2500000000) ≤ Real.cos (389/1024) ∧ Real.cos (389/1024) ≤ (1857416193/2000000000)) ∧ ((3708116389/10000000000) ≤ Real.sin (389/1024) ∧ Real.sin (389/1024) ≤ (370811639/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt182 : ((-250327219/2000000000) ≤ Real.cos (1737/1024) ∧ Real.cos (1737/1024) ≤ (-625818047/5000000000)) ∧ ((198427223/200000000) ≤ Real.sin (1737/1024) ∧ Real.sin (1737/1024) ≤ (9921361151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt183 : ((-9704654757/10000000000) ≤ Real.cos (5935/2048) ∧ Real.cos (5935/2048) ≤ (-2426163689/2500000000)) ∧ ((96496019/400000000) ≤ Real.sin (5935/2048) ∧ Real.sin (5935/2048) ≤ (603100119/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt184 : ((-6514236241/10000000000) ≤ Real.cos (4099/1024) ∧ Real.cos (4099/1024) ≤ (-81427953/125000000)) ∧ ((-7587142163/10000000000) ≤ Real.sin (4099/1024) ∧ Real.sin (4099/1024) ≤ (-3793571081/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt185 : ((1544223963/5000000000) ≤ Real.cos (5147/1024) ∧ Real.cos (5147/1024) ≤ (3088447927/10000000000)) ∧ ((-2377781127/2500000000) ≤ Real.sin (5147/1024) ∧ Real.sin (5147/1024) ≤ (-9511124507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt186 : ((4770462263/5000000000) ≤ Real.cos (12245/2048) ∧ Real.cos (12245/2048) ≤ (9540924527/10000000000)) ∧ ((-599024513/2000000000) ≤ Real.sin (12245/2048) ∧ Real.sin (12245/2048) ≤ (-748780641/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt187 : ((8326536151/10000000000) ≤ Real.cos (601/1024) ∧ Real.cos (601/1024) ≤ (1040817019/1250000000)) ∧ ((1384485367/2500000000) ≤ Real.sin (601/1024) ∧ Real.sin (601/1024) ≤ (5537941469/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt188 : ((145956661/1000000000) ≤ Real.cos (2917/2048) ∧ Real.cos (2917/2048) ≤ (1459566611/10000000000)) ∧ ((197858197/200000000) ≤ Real.sin (2917/2048) ∧ Real.sin (2917/2048) ≤ (9892909851/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt189 : ((-1498162309/2500000000) ≤ Real.cos (4533/2048) ∧ Real.cos (4533/2048) ≤ (-1198529847/2000000000)) ∧ ((40027539/50000000) ≤ Real.sin (4533/2048) ∧ Real.sin (4533/2048) ≤ (8005507801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp190 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 65 128 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 64 128 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (14039/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (14039/1024) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4865546633946774263/512000000000000000) := imul_nn (1214047286749113021/128000000000000000) (4865546633946774263/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3357077/1048576) (3376747/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (411/128) (9835/1048576) (by norm_num) hx2
  have hc2r : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246128547/1250000000) := cos_encl2 _ (411/128) (isub (-1996493001/2000000000) (-1246128547/1250000000) (imul_py (-1995193219/2000000000) (-4987763643/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-649891/1000000000) (649891/1000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-149823477/2500000000) := sin_encl2 _ (411/128) (iadd (-786461279/10000000000) (-149823477/2500000000) (imul_py (-692892833/10000000000) (-346431177/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-46784223/5000000000) (46784223/5000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1996493001/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1246128547/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-786461279/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-149823477/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1549600659/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-757177011/1250000000) := imul_px (-1549600659/2500000000) (-757177011/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-97667333/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-22759067/625000000) := imul_px (-97667333/2000000000) (-22759067/625000000) hp2 hs2 (by norm_num)
  have hS2 : (950399341/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (492822989/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-97667333/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-22759067/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15423417920624076961/1024000000000000000) := imul_nn (1924219423600562267/128000000000000000) (15423417920624076961/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2586155/1048576) (2616789/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5081/2048) (15317/1048576) (by norm_num) hx3
  have hc3r : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1951386813/2500000000) := cos_encl2 _ (5081/2048) (isub (-1996414389/2500000000) (-1951386813/2500000000) (imul_py (-1974005903/2500000000) (-1973795299/2500000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-11204243/1250000000) (11204243/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6251529257/10000000000) := sin_encl2 _ (5081/2048) (iadd (6020193377/10000000000) (6251529257/10000000000) (imul_nn (3067766993/5000000000) (767023581/1250000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-115340609/10000000000) (115340609/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1996414389/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1951386813/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (6020193377/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6251529257/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-375223449/1000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3543825429/10000000000) := imul_px (-375223449/1000000000) (-3543825429/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2733250301/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2937416679/10000000000) := imul_nn (2733250301/10000000000) (2937416679/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (24681437/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (398758483/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (561228409/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2573271607/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (973109326788731521/51200000000000000) := imul_nn (2428094573499854937/128000000000000000) (973109326788731521/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31425/262144) (41023/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (283/2048) (4799/262144) (by norm_num) hx4
  have hc4r : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (620618423/625000000) := cos_encl2 _ (283/2048) (isub (9877802113/10000000000) (620618423/625000000) (imul_nn (1980603717/2000000000) (1238084787/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-3152059/1250000000) (3152059/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1558764803/10000000000) := sin_encl2 _ (283/2048) (iadd (5979447/50000000) (1558764803/10000000000) (imul_nn (1377211693/10000000000) (137744251/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-181322293/10000000000) (181322293/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9877802113/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (620618423/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (5979447/50000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1558764803/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3646947451/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1914249779/5000000000) := imul_nn (3646947451/10000000000) (1914249779/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (441529983/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (75123283/1250000000) := imul_nn (441529983/10000000000) (75123283/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (147852413/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4227258041/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2686443619/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3174257871/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2259489885267482461/102400000000000000) := imul_nn (5637861007253384001/256000000000000000) (2259489885267482461/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3327019/1048576) (3371989/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3271/1024) (22485/1048576) (by norm_num) hx5
  have hc5r : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1246561671/1250000000) := cos_encl2 _ (3271/1024) (isub (-1249674831/1250000000) (-1246561671/1250000000) (imul_py (-1997218791/2000000000) (-9983798061/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-11304693/10000000000) (11304693/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4889557/156250000) := sin_encl2 _ (3271/1024) (iadd (-741323811/10000000000) (-4889557/156250000) (imul_py (-527188333/10000000000) (-263533563/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-107067739/5000000000) (107067739/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1249674831/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1246561671/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-741323811/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4889557/156250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1653161833/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1568154541/5000000000) := imul_px (-1653161833/5000000000) (-1568154541/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-15323089/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-19683149/2000000000) := imul_px (-15323089/625000000) (-19683149/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (389986659/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1090948959/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (488254839/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1537921063/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5030902237701031771/204800000000000000) := imul_nn (6276533420702604863/256000000000000000) (5030902237701031771/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (2971743/524288) (2996641/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (11657/2048) (12449/524288) (by norm_num) hx6
  have hc6r : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8434578667/10000000000) := cos_encl2 _ (11657/2048) (isub (2041879477/2500000000) (8434578667/10000000000) (imul_nn (4149939039/5000000000) (8302218497/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-13236017/1000000000) (13236017/1000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1343906759/2500000000) := sin_encl2 _ (11657/2048) (iadd (-1442865973/2500000000) (-1343906759/2500000000) (imul_py (-2787165587/5000000000) (-2786379877/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-98566359/5000000000) (98566359/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2041879477/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8434578667/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1442865973/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1343906759/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1126584251/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (76901477/312500000) := imul_nn (1126584251/5000000000) (76901477/312500000) hp6 hc6 (by norm_num)
  have hi6 : (-42096623/250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1482971161/10000000000) := imul_px (-42096623/250000000) (-1482971161/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2643155161/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3551796223/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (30296371/400000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (318574193/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6829658145650011989/256000000000000000) := imul_nn (6816523252137489637/256000000000000000) (6829658145650011989/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1566887/1048576) (1620825/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3113/2048) (26969/1048576) (by norm_num) hx7
  have hc7r : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (30576589/400000000) := cos_encl2 _ (3113/2048) (isub (250516979/10000000000) (30576589/400000000) (imul_nn (101476383/2000000000) (507549789/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-32108117/1250000000) (32108117/1250000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (2000033071/2000000000) := sin_encl2 _ (3113/2048) (iadd (2492688529/2500000000) (2000033071/2000000000) (imul_nn (2495952029/2500000000) (1997422271/2000000000) pt15.2 hd7.1 (by norm_num)) (imul_px (-6527/5000000) (6527/5000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (250516979/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (30576589/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2492688529/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (2000033071/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (12372363/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (200596983/10000000000) := imul_nn (12372363/2000000000) (200596983/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (2462144313/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2624233843/10000000000) := imul_nn (2462144313/10000000000) (2624233843/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (169063561/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1876196603/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (804888397/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (527138101/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29193279803655726353/1024000000000000000) := imul_nn (7284283720501190203/256000000000000000) (29193279803655726353/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482833/1048576) (3540783/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6859/2048) (28975/1048576) (by norm_num) hx8
  have hc8r : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1215595071/1250000000) := cos_encl2 _ (6859/2048) (isub (-9842366479/10000000000) (-1215595071/1250000000) (imul_py (-4892715741/5000000000) (-1956339113/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-56934997/10000000000) (56934997/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-894617689/5000000000) := sin_encl2 _ (6859/2048) (iadd (-116540903/500000000) (-894617689/5000000000) (imul_py (-2060420037/10000000000) (-2059633401/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-270398023/10000000000) (270398023/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9842366479/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1215595071/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-116540903/500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-894617689/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2356272209/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-87265517/400000000) := imul_px (-2356272209/10000000000) (-87265517/400000000) hp8 hc8 (by norm_num)
  have hi8 : (-111600027/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-40139433/1000000000) := imul_px (-111600027/2000000000) (-40139433/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (348744767/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1570755281/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2661553453/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1907855239/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (1924219423601374963/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30846835841235701329/1024000000000000000) := imul_nn (1924219423601374963/64000000000000000) (30846835841235701329/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5172311/1048576) (5233577/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5081/1024) (30633/1048576) (by norm_num) hx9
  have hc9r : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (688132307/2500000000) := cos_encl2 _ (5081/1024) (isub (2185292549/10000000000) (688132307/2500000000) (imul_nn (2468384001/10000000000) (154339861/625000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-70772863/2500000000) (70772863/2500000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1201752633/1250000000) := sin_encl2 _ (5081/1024) (iadd (-9762440013/10000000000) (-1201752633/1250000000) (imul_py (-9690298091/10000000000) (-4843081493/5000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-36070961/5000000000) (36070961/5000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2185292549/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (688132307/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9762440013/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1201752633/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (28153181/625000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (151925451/2500000000) := imul_nn (28153181/625000000) (151925451/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1077672917/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-495430739/2500000000) := imul_px (-1077672917/5000000000) (-495430739/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (799195663/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (435691417/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (506207619/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (916993761/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (806595558075486433/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16162996060277967291/512000000000000000) := imul_nn (806595558075486433/25600000000000000) (16162996060277967291/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (96163/1048576) (159837/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (125/1024) (31837/1048576) (by norm_num) hx10
  have hc10r : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992511567/2000000000) := cos_encl2 _ (125/1024) (isub (4942020251/5000000000) (1992511567/2000000000) (imul_nn (992101167/1000000000) (9925586667/10000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-1155349/312500000) (1155349/312500000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1519035679/10000000000) := sin_encl2 _ (125/1024) (iadd (457875263/5000000000) (1519035679/10000000000) (imul_nn (1217112471/10000000000) (608836867/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-60272389/2000000000) (60272389/2000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4942020251/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1992511567/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (457875263/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1519035679/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1888792433/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (63932431/312500000) := imul_nn (1888792433/10000000000) (63932431/312500000) hp10 hc10 (by norm_num)
  have hi10 : (34999101/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (38992253/1250000000) := imul_nn (34999101/2000000000) (38992253/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (20999907/78125000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4224294877/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (170300781/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1072962773/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-26401843/200000000) (-188999163/2500000000) hM hS10 (by norm_num)
  have e2 := imul_nn (932130681/1000000000) (29420555411/10000000000) hT hI10 (by norm_num)
  have e3 := icmul (1888792433/1000000000) (63932431/31250000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (2688913899/1000000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (49122936679/10000000000) := iadd (2688913899/1000000000) (49122936679/10000000000) (iadd (400060733/500000000) (28664558759/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3678133711/1000000000) (57914917753/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-335300867/5000000000) (-95794189/5000000000) hM hI10 (by norm_num)
  have f3 := icmul (34999101/200000000) (38992253/125000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (1057923289/312500000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (56835564437/10000000000) := isub (1057923289/312500000) (56835564437/10000000000) (isub (2310807843/625000000) (58585519487/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-63932431/1000000000) (-531222871/10000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (1197283699/5000000000) (1069164531/2500000000) hT hi10 (by norm_num)
  have hY := iadd (109702693/625000000) (3745435253/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (25845468331/10000000000) (28048356213/10000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-97480633/10000000000) (-9843497/2000000000) hM hi10 (by norm_num)
  have hYI := isub (3236835727/1250000000) (14072918423/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-115/512) (-99/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-470469095707/2500000000) (-18743409729/100000000) hm hsq (by norm_num)
  have hwi := imul_nn (25656738281/5000000000) (29990539551/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-385001382387/10000000000) (-354024104647/10000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (448981387/5000000000) (187103793/1000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-384103419613/10000000000) (-352153066717/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (151438291/156250000) (3067788961/2500000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-14675720007/2500000000) (-32800124509/10000000000) hw hi10 (by norm_num)
  have hZI := isub (42492175133/10000000000) (2217938621/312500000) g3 g4 (by norm_num)
  have hPR2 : (5453889883/2500000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (22655353123/5000000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5033682071/2500000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (11119917957/2500000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (5453889883/2500000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5033682071/2500000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (11/16) (23/32) (14039/1024) (1722623/8388608) (5453889883/2500000000) (5033682071/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (14039/1024) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14039/1024) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4865546633933998773/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (4865546633933998773/512000000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3376241/1048576) (3395471/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6613/2048) (9615/1048576) (by norm_num) hx2
  have hc2r : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953396841/10000000000) := cos_encl2 _ (6613/2048) (isub (-398793029/400000000) (-9953396841/10000000000) (imul_py (-2490455171/2500000000) (-4980700941/5000000000) pt27.1 hd2.1 (by norm_num)) (imul_nx (-8005041/10000000000) (8005041/10000000000) pt27.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-781617409/10000000000) := sin_encl2 _ (6613/2048) (iadd (-241086377/2500000000) (-781617409/10000000000) (imul_py (-87299981/1000000000) (-872963107/10000000000) pt27.2 hd2.1 (by norm_num)) (imul_nx (-45672849/5000000000) (45672849/5000000000) pt27.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-398793029/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953396841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-241086377/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-781617409/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-309527727/500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6047917999/10000000000) := imul_px (-309527727/500000000) (-6047917999/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-598790153/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-474929119/10000000000) := imul_px (-598790153/10000000000) (-474929119/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (190472273/500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3952082001/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-598790153/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-474929119/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7711708960299255971/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (7711708960299255971/512000000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2616783/1048576) (2647601/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5141/2048) (15409/1048576) (by norm_num) hx3
  have hc3r : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399238719/500000000) := cos_encl2 _ (5141/2048) (isub (-8159115381/10000000000) (-399238719/500000000) (imul_py (-1614476137/2000000000) (-2017877269/2500000000) pt28.1 hd3.1 (by norm_num)) (imul_px (-10841837/1250000000) (10841837/1250000000) pt28.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (6020884731/10000000000) := sin_encl2 _ (5141/2048) (iadd (1156599493/2000000000) (6020884731/10000000000) (imul_nn (1475405613/2500000000) (184445617/312500000) pt28.2 hd3.1 (by norm_num)) (imul_nx (-118624987/10000000000) (118624987/10000000000) pt28.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8159115381/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-399238719/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1156599493/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (6020884731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1916868707/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3625197001/10000000000) := imul_px (-1916868707/5000000000) (-3625197001/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1312780053/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2829043343/10000000000) := imul_nn (1312780053/5000000000) (2829043343/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-12145977/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (65377/2000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (2026769953/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (147132139/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9731093267874525681/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (9731093267874525681/512000000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (41021/262144) (50627/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (179/1024) (4803/262144) (by norm_num) hx4
  have hc4r : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (617466881/625000000) := cos_encl2 _ (179/1024) (isub (9814087519/10000000000) (617466881/625000000) (imul_nn (4922976179/5000000000) (9847605257/10000000000) pt29.1 hd4.1 (by norm_num)) (imul_px (-31864839/10000000000) (31864839/10000000000) pt29.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (239948223/1250000000) := sin_encl2 _ (179/1024) (iadd (1558438399/10000000000) (239948223/1250000000) (imul_nn (869433067/5000000000) (1739158049/10000000000) pt29.2 hd4.1 (by norm_num)) (imul_px (-36085547/2000000000) (36085547/2000000000) pt29.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9814087519/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (617466881/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1558438399/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (239948223/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3623423617/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (190452909/500000000) := imul_nn (3623423617/10000000000) (190452909/500000000) hp4 hc4 (by norm_num)
  have hi4 : (287692691/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (370050917/5000000000) := imul_nn (287692691/5000000000) (370050917/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (3599131663/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (206797159/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (520431067/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1547108029/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22594898852649231513/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (22594898852649231513/1024000000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3371609/1048576) (3416487/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6629/2048) (22439/1048576) (by norm_num) hx5
  have hc5r : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1241508811/1250000000) := cos_encl2 _ (6629/2048) (isub (-9975043057/10000000000) (-1241508811/1250000000) (imul_py (-9954696433/10000000000) (-1244052139/1250000000) pt30.1 hd5.1 (by norm_num)) (imul_nx (-79479/39062500) (79479/39062500) pt30.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-46097243/625000000) := sin_encl2 _ (6629/2048) (iadd (-1163824607/10000000000) (-46097243/625000000) (imul_py (-9507991/100000000) (-190116279/2000000000) pt30.2 hd5.1 (by norm_num)) (imul_nx (-213025507/10000000000) (213025507/10000000000) pt30.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9975043057/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1241508811/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1163824607/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-46097243/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3298930261/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-390449531/1250000000) := imul_px (-3298930261/10000000000) (-390449531/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-38489821/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-115979181/5000000000) := imul_px (-38489821/1000000000) (-115979181/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (150100701/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (253086733/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17738057/80000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (89445553/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25154511188479551719/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (25154511188479551719/1024000000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5993025/1048576) (6043071/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5877/1024) (25023/1048576) (by norm_num) hx6
  have hc6r : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1085040417/1250000000) := cos_encl2 _ (5877/1024) (isub (8430896291/10000000000) (1085040417/1250000000) (imul_nn (1069298947/1250000000) (8556828051/10000000000) pt31.1 hd6.1 (by norm_num)) (imul_nx (-24699057/2000000000) (24699057/2000000000) pt31.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4969334737/10000000000) := sin_encl2 _ (5877/1024) (iadd (-5379205009/10000000000) (-4969334737/10000000000) (imul_py (-64687583/125000000) (-2586766553/5000000000) pt31.2 hd6.1 (by norm_num)) (imul_px (-204198369/10000000000) (204198369/10000000000) pt31.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8430896291/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (1085040417/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-5379205009/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4969334737/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1162913273/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (633136247/2500000000) := imul_nn (1162913273/5000000000) (633136247/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1569420649/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-85680471/625000000) := imul_px (-1569420649/10000000000) (-85680471/625000000) hp6 hs6 (by norm_num)
  have hS6 : (656506987/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (44311149/125000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (161959119/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (18642127/125000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27318632582574426781/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (27318632582574426781/1024000000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1620687/1048576) (1674545/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1609/1024) (26929/1048576) (by norm_num) hx7
  have hc7r : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (50377839/2000000000) := cos_encl2 _ (1609/1024) (isub (-261742283/10000000000) (50377839/2000000000) (imul_py (-4927357/10000000000) (-4925731/10000000000) pt32.1 hd7.1 (by norm_num)) (imul_px (-128407463/5000000000) (128407463/5000000000) pt32.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000125329/10000000000) := sin_encl2 _ (1609/1024) (iadd (2499143637/2500000000) (10000125329/10000000000) (imul_nn (999670109/1000000000) (9999998787/10000000000) pt32.2 hd7.1 (by norm_num)) (imul_nx (-63271/5000000000) (63271/5000000000) pt32.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-261742283/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (50377839/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2499143637/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (10000125329/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-858577/125000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (33050261/5000000000) := imul_px (-858577/125000000) (33050261/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (2468520323/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2624223339/10000000000) := imul_nn (2468520323/10000000000) (2624223339/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (639335447/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1805496221/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3116356799/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4115593499/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29193279803630091139/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (29193279803630091139/1024000000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1770163/524288) (1798989/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (6971/2048) (14413/524288) (by norm_num) hx8
  have hc8r : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1916653649/2000000000) := cos_encl2 _ (6971/2048) (isub (-304045027/312500000) (-1916653649/2000000000) (imul_py (-9658179309/10000000000) (-48272649/50000000) pt33.1 hd8.1 (by norm_num)) (imul_nx (-14252311/2000000000) (14252311/2000000000) pt33.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1162862501/5000000000) := sin_encl2 _ (6971/2048) (iadd (-357215389/1250000000) (-1162862501/5000000000) (imul_py (-1296106907/5000000000) (-25912343/100000000) pt33.2 hd8.1 (by norm_num)) (imul_nx (-132754649/5000000000) (132754649/5000000000) pt33.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-304045027/312500000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1916653649/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-357215389/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1162862501/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1164618853/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2149895753/10000000000) := imul_px (-1164618853/5000000000) (-2149895753/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-342070861/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-65218699/1250000000) := imul_px (-342070861/5000000000) (-65218699/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (114052041/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1461096689/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2432215077/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3593843907/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7711708960302513019/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15453080452411901663/512000000000000000) := imul_nn (7711708960302513019/256000000000000000) (15453080452411901663/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5233419/1048576) (5294325/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10281/2048) (30453/1048576) (by norm_num) hx9
  have hc9r : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (3304800949/10000000000) := cos_encl2 _ (10281/2048) (isub (42967931/156250000) (3304800949/10000000000) (imul_nn (302673577/1000000000) (3028012763/10000000000) pt34.1 hd9.1 (by norm_num)) (imul_nx (-138394093/5000000000) (138394093/5000000000) pt34.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1887715521/2000000000) := sin_encl2 _ (10281/2048) (iadd (-4809238727/5000000000) (-1887715521/2000000000) (imul_py (-595658573/625000000) (-9526517891/10000000000) pt34.2 hd9.1 (by norm_num)) (imul_px (-43970143/5000000000) (43970143/5000000000) pt34.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (42967931/156250000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (3304800949/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4809238727/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-1887715521/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (283421173/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (364816017/5000000000) := imul_nn (283421173/5000000000) (364816017/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-265445233/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-972779537/5000000000) := imul_px (-265445233/1250000000) (-972779537/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (198736607/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2190728723/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (308653213/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1648284833/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3232599212053027129/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8097040479516699477/256000000000000000) := imul_nn (3232599212053027129/102400000000000000) (8097040479516699477/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (159477/1048576) (223499/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (187/1024) (32011/1048576) (by norm_num) hx10
  have hc10r : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9889157851/10000000000) := cos_encl2 _ (187/1024) (isub (1954739043/2000000000) (9889157851/10000000000) (imul_nn (9829135367/10000000000) (9833717699/10000000000) pt35.1 hd10.1 (by norm_num)) (imul_px (-6930019/1250000000) (6930019/1250000000) pt35.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (264530377/1250000000) := sin_encl2 _ (187/1024) (iadd (757493979/5000000000) (264530377/1250000000) (imul_nn (907596183/5000000000) (113502413/625000000) pt35.2 hd10.1 (by norm_num)) (imul_px (-37525551/1250000000) (37525551/1250000000) pt35.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (1954739043/2000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9889157851/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (757493979/5000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (264530377/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1867705981/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (203076491/1000000000) := imul_nn (1867705981/10000000000) (203076491/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (144753443/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (434576141/10000000000) := imul_nn (144753443/5000000000) (434576141/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2662652409/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4221493633/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (598160099/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1041430487/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-1319216761/10000000000) (-74887099/1000000000) hM hS10 (by norm_num)
  have e2 := imul_nn (8200751591/10000000000) (14305430889/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (1867705981/1000000000) (203076491/100000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (319482433/125000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (3010602493/625000000) := iadd (319482433/125000000) (3010602493/625000000) (iadd (688153483/1000000000) (6965497697/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (36504860517/10000000000) (57987821721/10000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-130178811/2000000000) (-168232527/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (144753443/500000000) (434576141/1000000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (16163665817/5000000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (13935911729/2500000000) := isub (16163665817/5000000000) (13935911729/2500000000) (isub (9168273261/2500000000) (458114967/78125000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-126922807/2000000000) (-525292307/10000000000) hM hr10 (by norm_num)
  have u2 := imul_nn (1984564049/5000000000) (5969480469/10000000000) hT hi10 (by norm_num)
  have hY := iadd (3334514063/10000000000) (2722094081/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (12803088021/5000000000) (27895253149/10000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-27161009/2000000000) (-81423811/10000000000) hM hi10 (by norm_num)
  have hYI := isub (25687599853/10000000000) (14015529097/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-115/512) (-99/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1889113197327/10000000000) (-1881563882827/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10282470703/2000000000) (60096435547/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-76726895843/2000000000) (-175710405879/5000000000) hw hr10 (by norm_num)
  have g2 := imul_nn (372105759/2500000000) (522329541/2000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-382146056179/10000000000) (-348809164053/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1920463203/2000000000) (12204173253/10000000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-82096352321/10000000000) (-13618142513/2500000000) hw hi10 (by norm_num)
  have hZI := isub (64074886067/10000000000) (47150262787/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1965195009/1000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (2724727489/625000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (235571999/125000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (1365177647/312500000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1965195009/1000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (235571999/125000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (11/16) (23/32) (7033/512) (1722623/8388608) (1965195009/1000000000) (235571999/125000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (3503/256) ≤ t) (h4 : t ≤ (7033/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (3503/256) ≤ t ∧ t ≤ (7033/512) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2r : (1214047286749113021/128000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2437452060442172761/256000000000000000) := imul_nn (1214047286749113021/128000000000000000) (2437452060442172761/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (209803/65536) (212213/65536) hx2r (by norm_num)
  have hd2 := dtrig _ (3297/1024) (1205/65536) (by norm_num) hx2
  have hc2r : (-9983842733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9953454019/10000000000) := cos_encl2 _ (3297/1024) (isub (-9983842733/10000000000) (-9953454019/10000000000) (imul_py (-2492372747/2500000000) (-2491951441/2500000000) pt36.1 hd2.1 (by norm_num)) (imul_nx (-2870349/2000000000) (2870349/2000000000) pt36.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1882523/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-119420989/2000000000) := sin_encl2 _ (3297/1024) (iadd (-1882523/19531250) (-119420989/2000000000) (imul_py (-195136083/2500000000) (-780412389/10000000000) pt36.2 hd2.1 (by norm_num)) (imul_nx (-45826861/2500000000) (45826861/2500000000) pt36.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9983842733/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9953454019/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1882523/19531250) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-119420989/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-758302577/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-5918357793/10000000000) := imul_px (-758302577/1250000000) (-5918357793/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-292829647/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-355040641/10000000000) := imul_px (-292829647/5000000000) (-355040641/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (491697423/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (4081642207/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-292829647/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-355040641/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3r : (1924219423600562267/128000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7726540226209069967/512000000000000000) := imul_nn (1924219423600562267/128000000000000000) (7726540226209069967/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2586409/1048576) (2647255/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5111/2048) (30423/1048576) (by norm_num) hx3
  have hc3r : (-4079858571/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1561407931/2000000000) := cos_encl2 _ (5111/2048) (isub (-4079858571/5000000000) (-1561407931/2000000000) (imul_py (-7985058837/10000000000) (-199542449/250000000) pt39.1 hd3.1 (by norm_num)) (imul_px (-34931661/2000000000) (34931661/2000000000) pt39.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (90400949/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (312577281/500000000) := sin_encl2 _ (5111/2048) (iadd (90400949/156250000) (312577281/500000000) (imul_nn (6017336309/10000000000) (6019870047/10000000000) pt39.2 hd3.1 (by norm_num)) (imul_nx (-231675573/10000000000) (231675573/10000000000) pt39.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4079858571/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1561407931/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (90400949/156250000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (312577281/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1852312923/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-684975917/2000000000) := imul_px (-1852312923/5000000000) (-684975917/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (634529611/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1419144627/5000000000) := imul_nn (634529611/2500000000) (1419144627/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (114476769/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (328381311/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (39049183/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2483248613/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4r : (2428094573499854937/128000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (487490412088122287/25600000000000000) := imul_nn (2428094573499854937/128000000000000000) (487490412088122287/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (31315/262144) (50605/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (5/32) (9645/262144) (by norm_num) hx4
  have hc4r : (1962847343/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9935432883/10000000000) := cos_encl2 _ (5/32) (isub (1962847343/2000000000) (9935432883/10000000000) (imul_nn (9871491759/10000000000) (9878177839/10000000000) pt42.1 hd4.1 (by norm_num)) (imul_px (-14313761/2500000000) (14313761/2500000000) pt42.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (595825631/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1919595307/10000000000) := sin_encl2 _ (5/32) (iadd (595825631/5000000000) (1919595307/10000000000) (imul_nn (1555096641/10000000000) (194518741/1250000000) pt42.2 hd4.1 (by norm_num)) (imul_px (-363445379/10000000000) (363445379/10000000000) pt42.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1962847343/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9935432883/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (595825631/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1919595307/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (433731893/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (183411403/500000000) := imul_nn (433731893/1250000000) (183411403/500000000) hp4 hc4 (by norm_num)
  have hi4 : (421312159/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (354363693/5000000000) := imul_nn (421312159/10000000000) (354363693/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1849404341/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2162495341/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2373771309/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3191975999/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5r : (5637861007253384001/256000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1131917683815528467/51200000000000000) := imul_nn (5637861007253384001/256000000000000000) (1131917683815528467/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (831871/262144) (854145/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3293/1024) (11137/262144) (by norm_num) hx5
  have hc5r : (-10003970059/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4965979029/5000000000) := cos_encl2 _ (3293/1024) (isub (-10003970059/10000000000) (-4965979029/5000000000) (imul_py (-124655799/125000000) (-9963464197/10000000000) pt45.1 hd5.1 (by norm_num)) (imul_nx (-31506139/10000000000) (31506139/10000000000) pt45.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-145658517/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-317252909/10000000000) := sin_encl2 _ (3293/1024) (iadd (-145658517/1250000000) (-317252909/10000000000) (imul_py (-46349697/625000000) (-740925893/10000000000) pt45.2 hd5.1 (by norm_num)) (imul_nx (-52959123/1250000000) (52959123/1250000000) pt45.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-10003970059/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4965979029/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-145658517/1250000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-317252909/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3146211357/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1485173279/5000000000) := imul_px (-3146211357/10000000000) (-1485173279/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-366472493/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-18976139/2000000000) := imul_px (-366472493/10000000000) (-18976139/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (22103893/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (338661031/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (7841011/39062500) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (387136913/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp49 rp50 h1 h2
  have hx6r : (6276533420702604863/256000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2520288869417434037/102400000000000000) := imul_nn (6276533420702604863/256000000000000000) (2520288869417434037/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (5943349/1048576) (6042571/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (11705/2048) (49611/1048576) (by norm_num) hx6
  have hc6r : (8166679849/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (54281461/62500000) := cos_encl2 _ (11705/2048) (isub (8166679849/10000000000) (54281461/62500000) (imul_nn (4210569427/5000000000) (1686114951/2000000000) pt48.1 hd6.1 (by norm_num)) (imul_nx (-50891801/2000000000) (50891801/2000000000) pt48.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-288855417/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4973341637/10000000000) := sin_encl2 _ (11705/2048) (iadd (-288855417/500000000) (-4973341637/10000000000) (imul_py (-5378234777/10000000000) (-6715269/12500000) pt48.2 hd6.1 (by norm_num)) (imul_px (-398873563/10000000000) (398873563/10000000000) pt48.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8166679849/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (54281461/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-288855417/500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4973341637/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2130256147/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1197968947/5000000000) := imul_nn (2130256147/10000000000) (1197968947/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-796864651/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1297282591/10000000000) := imul_px (-796864651/5000000000) (-1297282591/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (83839171/312500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1875291009/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (206784757/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1799812713/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7r : (6816523252137489637/256000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3421396519578070683/128000000000000000) := imul_nn (6816523252137489637/256000000000000000) (3421396519578070683/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1566463/1048576) (1674497/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3165/2048) (54017/1048576) (by norm_num) hx7
  have hc7r : (-261482639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (76881471/1000000000) := cos_encl2 _ (3165/2048) (isub (-261482639/10000000000) (76881471/1000000000) (imul_nn (253497631/10000000000) (6345861/250000000) pt51.1 hd7.1 (by norm_num)) (imul_px (-51498027/1000000000) (51498027/1000000000) pt51.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9970437189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1251231759/1250000000) := sin_encl2 _ (3165/2048) (iadd (9970437189/10000000000) (1251231759/1250000000) (imul_nn (311984793/312500000) (1999355577/2000000000) pt51.2 hd7.1 (by norm_num)) (imul_px (-13076187/10000000000) (13076187/10000000000) pt51.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-261482639/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (76881471/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9970437189/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1251231759/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-64569717/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (37969747/2000000000) := imul_px (-64569717/10000000000) (37969747/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1158404939/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (617950627/2500000000) := imul_nn (1158404939/5000000000) (617950627/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (523656751/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3940430753/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (21331089/78125000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4271615221/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp55 rp56 h1 h2
  have hx8r : (7284283720501190203/256000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14624712362640552991/512000000000000000) := imul_nn (7284283720501190203/256000000000000000) (14624712362640552991/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3482833/1048576) (3598127/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (6915/2048) (57647/1048576) (by norm_num) hx8
  have hc8r : (-1970676287/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9582803283/10000000000) := cos_encl2 _ (6915/2048) (isub (-1970676287/2000000000) (-9582803283/10000000000) (imul_py (-9725440931/10000000000) (-9710743787/10000000000) pt54.1 hd8.1 (by norm_num)) (imul_nx (-15992563/1250000000) (15992563/1250000000) pt54.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-572371443/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1788999661/10000000000) := sin_encl2 _ (6915/2048) (iadd (-572371443/2000000000) (-1788999661/10000000000) (imul_py (-581796717/2500000000) (-290458751/1250000000) pt54.2 hd8.1 (by norm_num)) (imul_nx (-534670347/10000000000) (534670347/10000000000) pt54.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-1970676287/2000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9582803283/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-572371443/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1788999661/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2210495471/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-31477109/156250000) := imul_px (-2210495471/10000000000) (-31477109/156250000) hp8 hc8 (by norm_num)
  have hi8 : (-80253191/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-47011327/1250000000) := imul_px (-80253191/1250000000) (-47011327/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (101947071/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1925895777/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (261044233/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (779104921/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp58 rp59 h1 h2
  have hx9r : (1924219423601374963/64000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15453080452411901663/512000000000000000) := imul_nn (1924219423601374963/64000000000000000) (15453080452411901663/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2586409/524288) (2647255/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5111/1024) (30423/524288) (by norm_num) hx9
  have hc9r : (2189736579/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1655047831/5000000000) := cos_encl2 _ (5111/1024) (isub (2189736579/10000000000) (1655047831/5000000000) (imul_nn (549519863/2000000000) (1376116463/5000000000) pt57.1 hd9.1 (by norm_num)) (imul_nx (-34866421/625000000) (34866421/625000000) pt57.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9773507859/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4718956559/5000000000) := sin_encl2 _ (5111/1024) (iadd (-9773507859/10000000000) (-4718956559/5000000000) (imul_py (-4806901651/5000000000) (-383904707/400000000) pt57.2 hd9.1 (by norm_num)) (imul_px (-159704557/10000000000) (159704557/10000000000) pt57.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2189736579/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1655047831/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9773507859/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4718956559/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (84282929/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (682305771/10000000000) := imul_nn (84282929/2000000000) (682305771/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2014600631/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1816325693/10000000000) := imul_px (-2014600631/10000000000) (-1816325693/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (829202929/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (652050387/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (73753233/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (32487483/156250000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10r : (806595558075486433/25600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8097040479516699477/256000000000000000) := imul_nn (806595558075486433/25600000000000000) (8097040479516699477/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (95989/1048576) (223499/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (39/256) (63755/1048576) (by norm_num) hx10
  have hc10r : (4886820857/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2494112647/2500000000) := cos_encl2 _ (39/256) (isub (4886820857/5000000000) (2494112647/2500000000) (imul_nn (9865911133/10000000000) (9884181169/10000000000) pt60.1 hd10.1 (by norm_num)) (imul_px (-92269419/10000000000) (92269419/10000000000) pt60.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (913773359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (132407789/625000000) := sin_encl2 _ (39/256) (iadd (913773359/10000000000) (132407789/625000000) (imul_nn (1514746461/10000000000) (758775761/5000000000) pt60.2 hd10.1 (by norm_num)) (imul_px (-300486551/5000000000) (300486551/5000000000) pt60.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4886820857/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2494112647/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (913773359/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (132407789/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (434506241/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1861772/9765625) := imul_nn (434506241/2500000000) (1861772/9765625) hp10 hc10 (by norm_num)
  have hi10 : (162494283/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (202420231/5000000000) := imul_nn (162494283/10000000000) (202420231/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2567227893/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1128664019/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (59061879/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1242019687/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (187111/1048576) := rpow_mid 11 (by norm_num) rp64 rp65 h1 h2
  have hx11r : (4199913570304705651/128000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16864397453597216679/512000000000000000) := imul_nn (4199913570304705651/128000000000000000) (16864397453597216679/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1463405/1048576) (1596307/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (747/512) (66451/1048576) (by norm_num) hx11
  have hc11r : (483781791/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (872780027/5000000000) := cos_encl2 _ (747/512) (isub (483781791/10000000000) (872780027/5000000000) (imul_nn (1113550643/10000000000) (557895601/5000000000) pt63.1 hd11.1 (by norm_num)) (imul_px (-157442213/2500000000) (157442213/2500000000) pt63.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4923444941/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5004133069/5000000000) := sin_encl2 _ (747/512) (iadd (4923444941/5000000000) (5004133069/5000000000) (imul_nn (1983520097/2000000000) (1987511107/2000000000) pt63.2 hd11.1 (by norm_num)) (imul_px (-70710603/10000000000) (70710603/10000000000) pt63.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (483781791/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (872780027/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4923444941/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (5004133069/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (80094859/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (62296579/2000000000) := imul_nn (80094859/10000000000) (62296579/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1592041/9765625) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (357180917/2000000000) := imul_nn (1592041/9765625) (357180917/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (20682209/78125000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4826138971/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (746599/4000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4269943959/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-678675793/5000000000) (-20682209/312500000) hM hS11 (by norm_num)
  have e2 := imul_nn (1021615741/400000000) (58653351297/10000000000) hT hI11 (by norm_num)
  have e3 := icmul (881043449/10000000000) (685262369/2000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (6266021347/2500000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (30708916227/5000000000) := iadd (6266021347/2500000000) (30708916227/5000000000) (iadd (24183041939/10000000000) (57991520609/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (36224889063/10000000000) (66293428483/10000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-1200921739/10000000000) (-746599/16000000) hM hI11 (by norm_num)
  have f3 := icmul (17512451/9765625) (3928990087/2000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (17046563003/10000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (24780800199/5000000000) := isub (17046563003/10000000000) (24780800199/5000000000) (isub (18345756719/5000000000) (33747175111/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-17520913/2000000000) (-10011857/5000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (5576919623/2500000000) (1226588569/500000000) hT hi11 (by norm_num)
  have hY := iadd (22220073927/10000000000) (12255873833/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (136998189/1250000000) (1069657813/2500000000) hT hr11 (by norm_num)
  have v2 := imul_py (-100457133/2000000000) (-1592041/39062500) hM hi11 (by norm_num)
  have hYI := isub (187943501/1250000000) (4780916917/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1888976478577/10000000000) (-37484085083/200000000) hm hsq (by norm_num)
  have hwi := imul_nn (1870803833/312500000) (7033/1024) hT h2s (by norm_num)
  have g1 := imul_py (-29419193107/5000000000) (-15011412547/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (487980467/500000000) (1226588569/1000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-24539388437/5000000000) (-2745526857/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (479493661/10000000000) (1069657813/5000000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-67470635081/2000000000) (-152771072767/5000000000) hw hi11 (by norm_num)
  have hZI := isub (61204327839/2000000000) (339492491031/10000000000) g3 g4 (by norm_num)
  have hPR2 : (12436402639/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (25143498023/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3394890059/2000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (10276347841/2000000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (12436402639/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3394890059/2000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (23/32) (3/4) (7033/512) (187111/1048576) (12436402639/10000000000) (3394890059/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (14093/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (14093/1024) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4884261607821916781/512000000000000000) := imul_nn (2437452060435772731/256000000000000000) (4884261607821916781/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (848757/262144) (853643/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3325/1024) (2443/262144) (by norm_num) hx2
  have hc2r : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9934180469/10000000000) := cos_encl2 _ (3325/1024) (isub (-4977117721/5000000000) (-9934180469/10000000000) (imul_py (-9944423873/10000000000) (-4971996019/5000000000) pt66.1 hd2.1 (by norm_num)) (imul_nx (-9811569/10000000000) (9811569/10000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-960101007/10000000000) := sin_encl2 _ (3325/1024) (iadd (-45819879/400000000) (-960101007/10000000000) (imul_py (-1052821851/10000000000) (-1052776131/10000000000) pt66.2 hd2.1 (by norm_num)) (imul_nx (-23168781/2500000000) (23168781/2500000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9934180469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-960101007/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-38630463/62500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-75453021/125000000) := imul_px (-38630463/62500000) (-75453021/125000000) hp2 hc2 (by norm_num)
  have hi2 : (-711272363/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-583379951/10000000000) := imul_px (-711272363/10000000000) (-583379951/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (23869537/62500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (49546979/125000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-711272363/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-583379951/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15482742984212202907/1024000000000000000) := imul_nn (3863270113098131437/256000000000000000) (15482742984212202907/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323579/524288) (1338821/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (325/128) (7621/524288) (by norm_num) hx3
  have hc3r : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1019474229/1250000000) := cos_encl2 _ (325/128) (isub (-32505557/39062500) (-1019474229/1250000000) (imul_py (-329561737/400000000) (-8238172999/10000000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-82379167/10000000000) (82379167/10000000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893525421/5000000000) := sin_encl2 _ (325/128) (iadd (221877129/400000000) (2893525421/5000000000) (imul_nn (5666690169/10000000000) (2833644449/5000000000) pt67.2 hd3.1 (by norm_num)) (imul_nx (-14970243/1250000000) (14970243/1250000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1019474229/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2893525421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3910000979/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-57856909/156250000) := imul_px (-3910000979/10000000000) (-57856909/156250000) hp3 hc3 (by norm_num)
  have hi3 : (629595359/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2719171417/10000000000) := imul_nn (629595359/2500000000) (2719171417/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-90875059/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (16307259/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1807109073/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1067895733/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (976852321563757627/51200000000000000) := imul_nn (4874904120874815807/256000000000000000) (976852321563757627/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (202413/1048576) (240979/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (433/2048) (19283/1048576) (by norm_num) hx4
  have hc4r : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907959289/5000000000) := cos_encl2 _ (433/2048) (isub (9737082219/10000000000) (4907959289/5000000000) (imul_nn (9775673771/10000000000) (4888663513/5000000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-602993/156250000) (602993/156250000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1139171793/5000000000) := sin_encl2 _ (433/2048) (iadd (1918384483/10000000000) (1139171793/5000000000) (imul_nn (524546653/2500000000) (2098541457/10000000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-179802129/10000000000) (179802129/10000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4907959289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1139171793/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3594992769/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3784555709/10000000000) := imul_nn (3594992769/10000000000) (3784555709/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (708279769/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (878421939/10000000000) := imul_nn (708279769/10000000000) (878421939/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (350411771/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4045471853/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1257694421/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (602842681/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2268180849994631407/102400000000000000) := imul_nn (11319176838142463511/512000000000000000) (2268180849994631407/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3416199/1048576) (3460985/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1679/512) (22393/1048576) (by norm_num) hx5
  have hc5r : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1974752797/2000000000) := cos_encl2 _ (1679/512) (isub (-9934652217/10000000000) (-1974752797/2000000000) (imul_py (-4952668733/5000000000) (-618942421/625000000) pt69.1 hd5.1 (by norm_num)) (imul_nx (-29314751/10000000000) (29314751/10000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534557/39062500) := sin_encl2 _ (1679/512) (iadd (-316845807/2000000000) (-4534557/39062500) (imul_py (-1372694323/10000000000) (-171547663/1250000000) pt69.2 hd5.1 (by norm_num)) (imul_nx (-26441839/1250000000) (26441839/1250000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1974752797/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534557/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3285572267/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-194078693/625000000) := imul_px (-3285572267/10000000000) (-194078693/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-523933689/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-365081587/10000000000) := imul_px (-523933689/10000000000) (-365081587/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (218545443/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (188042553/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1991455153/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1324565909/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5050253239968704377/204800000000000000) := imul_nn (12601444347074341993/512000000000000000) (5050253239968704377/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6042291/1048576) (6092109/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5925/1024) (24909/1048576) (by norm_num) hx6
  have hc6r : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8903191499/10000000000) := cos_encl2 _ (5925/1024) (isub (8674165551/10000000000) (8903191499/10000000000) (imul_nn (8787438479/10000000000) (8789918571/10000000000) pt70.1 hd6.1 (by norm_num)) (imul_nx (-3539779/312500000) (3539779/312500000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2279108619/5000000000) := sin_encl2 _ (5925/1024) (iadd (-4977172969/10000000000) (-2279108619/5000000000) (imul_py (-2384183903/5000000000) (-4767022401/10000000000) pt70.2 hd6.1 (by norm_num)) (imul_px (-208805163/10000000000) (208805163/10000000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8903191499/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2279108619/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1196468549/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (649392083/2500000000) := imul_nn (1196468549/5000000000) (649392083/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-1452124993/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1257472787/10000000000) := imul_px (-1452124993/10000000000) (-1257472787/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2611482541/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3537781097/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (6741627/125000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1391659031/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6855927932662270743/256000000000000000) := imul_nn (13685586078299447507/512000000000000000) (6855927932662270743/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (837227/524288) (864149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3323/2048) (13461/524288) (by norm_num) hx7
  have hc7r : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816701/10000000000) := cos_encl2 _ (3323/2048) (isub (-386897937/5000000000) (-260816701/10000000000) (imul_py (-258695777/5000000000) (-517221021/10000000000) pt71.1 hd7.1 (by norm_num)) (imul_px (-1602527/62500000) (1602527/62500000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1999978053/2000000000) := sin_encl2 _ (3323/2048) (iadd (4985015413/5000000000) (1999978053/2000000000) (imul_nn (9983314761/10000000000) (998660633/1000000000) pt71.2 hd7.1 (by norm_num)) (imul_nx (-2656787/2000000000) (2656787/2000000000) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-260816701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1999978053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-8122351/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-32202597/5000000000) := imul_px (-8122351/400000000) (-32202597/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1230982853/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1312080827/5000000000) := imul_nn (1230982853/5000000000) (1312080827/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1204211883/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3473375903/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1500647933/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (803164137/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29305569646906485611/1024000000000000000) := imul_nn (14624712362627710733/512000000000000000) (29305569646906485611/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (449709/131072) (456915/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7083/2048) (3603/131072) (by norm_num) hx8
  have hc8r : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1882559501/2000000000) := cos_encl2 _ (7083/2048) (isub (-9587711277/10000000000) (-1882559501/2000000000) (imul_py (-4751024699/5000000000) (-1187307423/1250000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-85661879/10000000000) (85661879/10000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1426940247/5000000000) := sin_encl2 _ (7083/2048) (iadd (-3377455997/10000000000) (-1426940247/5000000000) (imul_py (-311625693/1000000000) (-3115079561/10000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-261199067/10000000000) (261199067/10000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1882559501/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1426940247/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-143456719/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-8248643/39062500) := imul_px (-143456719/625000000) (-8248643/39062500) hp8 hc8 (by norm_num)
  have hi8 : (-404283143/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-160058797/2500000000) := imul_px (-404283143/5000000000) (-160058797/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (56558131/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (272344659/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (109636479/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3375585497/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30965485968411905323/1024000000000000000) := imul_nn (3863270113099763093/128000000000000000) (30965485968411905323/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1323579/262144) (1338821/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (325/64) (7621/262144) (by norm_num) hx9
  have hc9r : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1923928763/5000000000) := cos_encl2 _ (325/64) (isub (3303365777/10000000000) (1923928763/5000000000) (imul_nn (3574855991/10000000000) (223522957/625000000) pt73.1 hd9.1 (by norm_num)) (imul_nx (-135745107/5000000000) (135745107/5000000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2307672511/2500000000) := sin_encl2 _ (325/64) (iadd (-9442579329/10000000000) (-2307672511/2500000000) (imul_py (-1867721573/2000000000) (-2333665377/2500000000) pt73.2 hd9.1 (by norm_num)) (imul_px (-12996433/1250000000) (12996433/1250000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1923928763/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2307672511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (680917563/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (849527749/10000000000) := imul_nn (680917563/10000000000) (849527749/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1042363589/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1902707539/10000000000) := imul_px (-1042363589/5000000000) (-1902707539/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (31761353/400000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (552812761/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (54001201/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (736438979/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16225165857788830617/512000000000000000) := imul_nn (1619408095902054263/51200000000000000) (16225165857788830617/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (287489/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (499/2048) (32001/1048576) (by norm_num) hx10
  have hc10r : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (391130353/400000000) := cos_encl2 _ (499/2048) (isub (9626488349/10000000000) (391130353/400000000) (imul_nn (9700113909/10000000000) (1940926653/2000000000) pt74.1 hd10.1 (by norm_num)) (imul_px (-1840639/250000000) (1840639/250000000) pt74.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (677164523/2500000000) := sin_encl2 _ (499/2048) (iadd (2115192301/10000000000) (677164523/2500000000) (imul_nn (120568173/500000000) (2412486933/10000000000) pt74.2 hd10.1 (by norm_num)) (imul_px (-296171159/10000000000) (296171159/10000000000) pt74.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (391130353/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (677164523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1839575459/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2007991499/10000000000) := imul_nn (1839575459/10000000000) (2007991499/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (404203039/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (139057539/2500000000) := imul_nn (404203039/10000000000) (139057539/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (658402321/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4219242543/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (512205441/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1014554057/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11r : (8432198726792176661/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33793538079560013459/1024000000000000000) := imul_nn (8432198726792176661/256000000000000000) (33793538079560013459/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1596295/1048576) (1663097/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3183/2048) (33401/1048576) (by norm_num) hx11
  have hc11r : (-1220909/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (121114087/2500000000) := cos_encl2 _ (3183/2048) (isub (-1220909/80000000) (121114087/2500000000) (imul_nn (82939631/5000000000) (165963461/10000000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-318492887/10000000000) (318492887/10000000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9988263579/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (10003909259/10000000000) := sin_encl2 _ (3183/2048) (iadd (9988263579/10000000000) (10003909259/10000000000) (imul_nn (4996775063/5000000000) (1249827839/1250000000) pt75.2 hd11.1 (by norm_num)) (imul_px (-5286547/10000000000) (5286547/10000000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1220909/80000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (121114087/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9988263579/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (10003909259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-29351897/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (23293649/2500000000) := imul_px (-29351897/10000000000) (23293649/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1782332291/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1924033411/10000000000) := imul_nn (1782332291/10000000000) (1924033411/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2604257387/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4312417139/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (573634433/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (158125661/400000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-336907589/2500000000) (-73244739/1000000000) hM hS11 (by norm_num)
  have e2 := imul_nn (31518523181/10000000000) (1700183823/312500000) hT hI11 (by norm_num)
  have e3 := icmul (-322870867/10000000000) (256230139/2500000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (14924010979/5000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (27349177751/5000000000) := iadd (14924010979/5000000000) (27349177751/5000000000) (iadd (1206835713/400000000) (26836717473/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (35772933989/10000000000) (11870096629/2000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-1235356727/10000000000) (-645338737/10000000000) hM hI11 (by norm_num)
  have f3 := icmul (19605655201/10000000000) (21164367521/10000000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (3050781041/2000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (40980184671/10000000000) := isub (3050781041/2000000000) (40980184671/10000000000) (isub (18209136363/5000000000) (236663437/39062500) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-14558531/5000000000) (2293117/2500000000) hM hr11 (by norm_num)
  have u2 := imul_nn (3060337647/1250000000) (26479885607/10000000000) hT hi11 (by norm_num)
  have hY := iadd (12226792057/5000000000) (1059562323/400000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3155947/78125000) (160291697/1250000000) hT hr11 (by norm_num)
  have v2 := imul_py (-601260441/10000000000) (-125320239/2500000000) hM hi11 (by norm_num)
  have hYI := isub (4865987/500000000) (1883594017/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-115/512) (-99/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-948181958199/5000000000) (-944400348663/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12877807617/2500000000) (60211791993/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-8834647089/5000000000) (1113237567/2000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (9181012941/10000000000) (5792474977/5000000000) hwi hi11 (by norm_num)
  have hZ := iadd (-8488281237/10000000000) (17151137789/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-22091629/1250000000) (28051047/500000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-364866753457/10000000000) (-33664704741/1000000000) hw hi11 (by norm_num)
  have hZI := isub (168235157189/5000000000) (365427774397/10000000000) g3 g4 (by norm_num)
  have hPR2 : (16539187759/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (10650374077/2500000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (16861125729/10000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (5462489629/1250000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (16539187759/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (16861125729/10000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (11/16) (23/32) (14093/1024) (3226731/16777216) (16539187759/10000000000) (16861125729/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (11/16) ≤ σ) (h2 : σ ≤ (23/32)) (h3 : (14093/1024) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14093/1024) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-5/16) ≤ σ - 1 ∧ σ - 1 ≤ (-9/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (10194231/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10417461/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4884261607809092151/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (4884261607809092151/512000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3414569/1048576) (3433943/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (209/64) (9687/1048576) (by norm_num) hx2
  have hc2r : (-3973843/4000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982265189/2000000000) := cos_encl2 _ (209/64) (isub (-3973843/4000000) (-1982265189/2000000000) (imul_py (-9923178447/10000000000) (-4961377499/5000000000) pt78.1 hd2.1 (by norm_num)) (imul_nx (-11429053/10000000000) (11429053/10000000000) pt78.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1328818451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1145420187/10000000000) := sin_encl2 _ (209/64) (iadd (-1328818451/10000000000) (-1145420187/10000000000) (imul_py (-309286429/2500000000) (-618546461/5000000000) pt78.2 hd2.1 (by norm_num)) (imul_nx (-18334547/2000000000) (18334547/2000000000) pt78.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3973843/4000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1982265189/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1328818451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1145420187/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-154217163/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6022354733/10000000000) := imul_px (-154217163/250000000) (-6022354733/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-165020399/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-695984243/10000000000) := imul_px (-165020399/2000000000) (-695984243/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (95782837/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3977645267/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-165020399/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-695984243/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (3808543/8388608) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7883139/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7741371492093269777/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (7741371492093269777/512000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (334663/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5259/2048) (1913/131072) (by norm_num) hx3
  have hc3r : (-8478084979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8318758011/10000000000) := cos_encl2 _ (5259/2048) (isub (-8478084979/10000000000) (-8318758011/10000000000) (imul_py (-8398868767/10000000000) (-8397974223/10000000000) pt79.1 hd3.1 (by norm_num)) (imul_px (-19804053/2500000000) (19804053/2500000000) pt79.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1060891011/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1387549163/2500000000) := sin_encl2 _ (5259/2048) (iadd (1060891011/2000000000) (1387549163/2500000000) (imul_nn (1356759203/2500000000) (1085522979/2000000000) pt79.2 hd3.1 (by norm_num)) (imul_nx (-122581757/10000000000) (122581757/10000000000) pt79.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8478084979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8318758011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1060891011/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1387549163/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-3983612201/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3776830147/10000000000) := imul_px (-3983612201/10000000000) (-3776830147/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2408295293/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (162992521/625000000) := imul_nn (2408295293/10000000000) (162992521/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-152298721/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2510189/125000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (791596649/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1911896093/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (6194255/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (808563/2097152) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9768523215624737547/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (9768523215624737547/512000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (240741/1048576) (279451/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (127/512) (19355/1048576) (by norm_num) hx4
  have hc4r : (9646969089/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4869627589/5000000000) := cos_encl2 _ (127/512) (isub (9646969089/10000000000) (4869627589/5000000000) (imul_nn (1211535803/1250000000) (9693937843/10000000000) pt80.1 hd4.1 (by norm_num)) (imul_px (-9063467/2000000000) (9063467/2000000000) pt80.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (455151663/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (164627817/625000000) := sin_encl2 _ (127/512) (iadd (455151663/2000000000) (164627817/625000000) (imul_nn (613673143/2500000000) (491022163/2000000000) pt80.2 hd4.1 (by norm_num)) (imul_px (-178934257/10000000000) (178934257/10000000000) pt80.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9646969089/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4869627589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (455151663/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (164627817/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (890430607/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1877498957/5000000000) := imul_nn (890430607/2500000000) (1877498957/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (52514029/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (126945459/1250000000) := imul_nn (52514029/625000000) (126945459/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (3409423707/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1977906517/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1211708881/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (585491953/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5276367/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (2774267/8388608) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22681808499920622531/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (22681808499920622531/1024000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1730395/524288) (1752741/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6803/2048) (11173/524288) (by norm_num) hx5
  have hc5r : (-9876297479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9797680751/10000000000) := cos_encl2 _ (6803/2048) (isub (-9876297479/10000000000) (-9797680751/10000000000) (imul_py (-9838106111/10000000000) (-9835872119/10000000000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-4773921/1250000000) (4773921/1250000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2001770741/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1582047847/10000000000) := sin_encl2 _ (6803/2048) (iadd (-2001770741/10000000000) (-1582047847/10000000000) (imul_py (-1792112767/10000000000) (-1791705821/10000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-104828987/5000000000) (104828987/5000000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9876297479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9797680751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2001770741/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1582047847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1633136641/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-192583201/625000000) := imul_px (-1633136641/5000000000) (-192583201/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-662022413/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-497547689/10000000000) := imul_px (-662022413/10000000000) (-497547689/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (5726017/400000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (437240909/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1761395349/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (607478019/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4628321/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2447435/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25251266199817816253/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (25251266199817816253/1024000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (380755/65536) (383853/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (11947/2048) (1549/65536) (by norm_num) hx6
  have hc6r : (4450282559/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108564119/10000000000) := cos_encl2 _ (11947/2048) (isub (4450282559/5000000000) (9108564119/10000000000) (imul_nn (9003306833/10000000000) (2251455601/2500000000) pt82.1 hd6.1 (by norm_num)) (imul_nx (-20548343/2000000000) (20548343/2000000000) pt82.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4559717059/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4132782071/10000000000) := sin_encl2 _ (11947/2048) (iadd (-4559717059/10000000000) (-4132782071/10000000000) (imul_py (-4346856663/10000000000) (-4345642467/10000000000) pt82.2 hd6.1 (by norm_num)) (imul_px (-53215099/2500000000) (53215099/2500000000) pt82.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4450282559/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9108564119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4559717059/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4132782071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2455393817/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2657487229/10000000000) := imul_nn (2455393817/10000000000) (2657487229/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-665164657/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-114010823/1000000000) := imul_px (-665164657/5000000000) (-114010823/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1299272121/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (3531969047/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (86213207/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (644901923/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (4142909/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (4402661/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27423711730623363247/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (27423711730623363247/1024000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (864087/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (857/512) (13481/524288) (by norm_num) hx7
  have hc7r : (-1284262141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-772389961/10000000000) := cos_encl2 _ (857/512) (isub (-1284262141/10000000000) (-772389961/10000000000) (imul_py (-1028496051/10000000000) (-1028156051/10000000000) pt83.1 hd7.1 (by norm_num)) (imul_px (-25576609/1000000000) (25576609/1000000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4958617621/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4986707433/5000000000) := sin_encl2 _ (857/512) (iadd (4958617621/5000000000) (4986707433/5000000000) (imul_nn (9943680927/10000000000) (9946969181/10000000000) pt83.2 hd7.1 (by norm_num)) (imul_nx (-5289137/2000000000) (5289137/2000000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1284262141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-772389961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4958617621/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4986707433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-67402969/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-38146273/2000000000) := imul_px (-67402969/2000000000) (-38146273/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (2448928543/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (523442801/2000000000) := imul_nn (2448928543/10000000000) (523442801/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (2261529397/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1670618841/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1439997289/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3907017851/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3763775/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29305569646880751793/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (29305569646880751793/1024000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (913717/262144) (928203/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7195/2048) (7243/262144) (by norm_num) hx8
  have hc8r : (-4708916043/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9213628529/10000000000) := cos_encl2 _ (7195/2048) (isub (-4708916043/5000000000) (-9213628529/10000000000) (imul_py (-372700343/400000000) (-232848801/250000000) pt84.1 hd8.1 (by norm_num)) (imul_nx (-100323511/10000000000) (100323511/10000000000) pt84.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1944211947/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3372155159/10000000000) := sin_encl2 _ (7195/2048) (iadd (-1944211947/5000000000) (-3372155159/10000000000) (imul_py (-907745627/2500000000) (-725919309/2000000000) pt84.2 hd8.1 (by norm_num)) (imul_nx (-128720693/5000000000) (128720693/5000000000) pt84.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4708916043/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9213628529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1944211947/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3372155159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1127319129/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-129185709/625000000) := imul_px (-1127319129/5000000000) (-129185709/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-465446251/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-151300827/2000000000) := imul_px (-465446251/5000000000) (-151300827/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (6891139/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (637133169/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (487275519/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (787628429/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (3458261/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (14469/65536) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7741371492096539353/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (7741371492096539353/256000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5354609/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5259/1024) (30607/1048576) (by norm_num) hx9
  have hc9r : (1920163639/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (874864249/2000000000) := cos_encl2 _ (5259/1024) (isub (1920163639/5000000000) (874864249/2000000000) (imul_nn (410644921/1000000000) (4108199313/10000000000) pt85.1 hd9.1 (by norm_num)) (imul_nx (-66530483/2500000000) (66530483/2500000000) pt85.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2309269931/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8993366429/10000000000) := sin_encl2 _ (5259/1024) (iadd (-2309269931/2500000000) (-8993366429/10000000000) (imul_py (-9117165043/10000000000) (-911328111/1000000000) pt85.2 hd9.1 (by norm_num)) (imul_px (-119914681/10000000000) (119914681/10000000000) pt85.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1920163639/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (874864249/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2309269931/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8993366429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (197900147/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (965760103/10000000000) := imul_nn (197900147/2500000000) (965760103/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-407871419/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-926894199/5000000000) := imul_px (-407871419/2000000000) (-926894199/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (798491727/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (2240026441/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-90255019/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (648362659/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (3206045/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1722623/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3245033171555189923/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (3245033171555189923/102400000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (143565/524288) (175411/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (623/2048) (15923/524288) (by norm_num) hx10
  have hc10r : (9445501833/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1203980041/1250000000) := cos_encl2 _ (623/2048) (isub (9445501833/10000000000) (1203980041/1250000000) (imul_nn (4768235501/5000000000) (9540871159/10000000000) pt86.1 hd10.1 (by norm_num)) (imul_px (-90969169/10000000000) (90969169/10000000000) pt86.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2704148109/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (25664497/78125000) := sin_encl2 _ (623/2048) (iadd (2704148109/10000000000) (25664497/78125000) (imul_nn (1496955581/5000000000) (2995292563/10000000000) pt86.2 hd10.1 (by norm_num)) (imul_px (-289763053/10000000000) (289763053/10000000000) pt86.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9445501833/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1203980041/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2704148109/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (25664497/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (180498981/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1977924071/10000000000) := imul_nn (180498981/1000000000) (1977924071/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (516749651/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (674594923/10000000000) := imul_nn (516749651/10000000000) (674594923/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2603481537/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (263621907/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (53311829/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1971320241/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (2993771/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (3226731/16777216) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11r : (16896769039767118681/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (846457031298139839/25600000000000000) := imul_nn (16896769039767118681/512000000000000000) (846457031298139839/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1662587/1048576) (1728901/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (207/128) (33157/1048576) (by norm_num) hx11
  have hc11r : (-779614941/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-147643911/10000000000) := cos_encl2 _ (207/128) (isub (-779614941/10000000000) (-147643911/10000000000) (imul_py (-9274907/200000000) (-231756751/5000000000) pt87.1 hd11.1 (by norm_num)) (imul_px (-315869591/10000000000) (315869591/10000000000) pt87.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (623098943/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500976327/2500000000) := sin_encl2 _ (207/128) (iadd (623098943/625000000) (2500976327/2500000000) (imul_nn (9984247171/10000000000) (399569649/400000000) pt87.2 hd11.1 (by norm_num)) (imul_nx (-14664083/10000000000) (14664083/10000000000) pt87.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-779614941/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-147643911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (623098943/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2500976327/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-9371369/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-26345971/10000000000) := imul_px (-9371369/625000000) (-26345971/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (355799779/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (481008163/2500000000) := imul_nn (355799779/2000000000) (481008163/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2453539633/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (4191604541/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (2205493527/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3895352893/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (703069/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (3039367/16777216) := rpow_mid 12 (by norm_num) rp89 rp90 h1 h2
  have hx12r : (35019789415449078859/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (877172047375479229/25600000000000000) := imul_nn (35019789415449078859/1024000000000000000) (877172047375479229/25600000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1459137/524288) (1493567/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (5767/2048) (17215/524288) (by norm_num) hx12
  have hc12r : (-4789702877/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9364188477/10000000000) := cos_encl2 _ (5767/2048) (isub (-4789702877/5000000000) (-9364188477/10000000000) (imul_py (-473717539/500000000) (-9469243451/10000000000) pt88.1 hd12.1 (by norm_num)) (imul_px (-52527487/5000000000) (52527487/5000000000) pt88.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1443332837/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (87764279/250000000) := sin_encl2 _ (5767/2048) (iadd (1443332837/5000000000) (87764279/250000000) (imul_nn (1598878023/5000000000) (799870197/2500000000) pt88.2 hd12.1 (by norm_num)) (imul_nx (-77772593/2500000000) (77772593/2500000000) pt88.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4789702877/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9364188477/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1443332837/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (87764279/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-867704443/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-392417349/2500000000) := imul_px (-867704443/5000000000) (-392417349/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (241938251/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (317988221/5000000000) := imul_nn (241938251/5000000000) (317988221/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (718130747/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (524387029/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2689370029/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (906265867/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (1327525/8388608) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2876631/16777216) := rpow_mid 13 (by norm_num) rp92 rp93 h1 h2
  have hx13r : (36147831294692221707/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (90542712318423779/2560000000000000) := imul_nn (36147831294692221707/1024000000000000000) (90542712318423779/2560000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1018321/262144) (1036079/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (8025/2048) (8879/262144) (by norm_num) hx13
  have hc13r : (-7368602023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-430600789/625000000) := cos_encl2 _ (8025/2048) (isub (-7368602023/10000000000) (-430600789/625000000) (imul_py (-3565576291/5000000000) (-1425412413/2000000000) pt91.1 hd13.1 (by norm_num)) (imul_nx (-237449441/10000000000) (237449441/10000000000) pt91.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7252005201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1691227423/2500000000) := sin_encl2 _ (8025/2048) (iadd (-7252005201/10000000000) (-1691227423/2500000000) (imul_py (-1752617023/2500000000) (-7006446801/10000000000) pt91.2 hd13.1 (by norm_num)) (imul_nx (-241537109/10000000000) (241537109/10000000000) pt91.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-7368602023/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-430600789/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7252005201/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1691227423/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-252684939/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-68144001/625000000) := imul_px (-252684939/2000000000) (-68144001/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-621716469/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-267642341/2500000000) := imul_px (-621716469/5000000000) (-267642341/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-136323487/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (1531631129/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1445937091/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3460759971/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have e1 := imul_nx (-59829341/1250000000) (170404359/10000000000) hM hS13 (by norm_num)
  have e2 := imul_nn (2487498953/1250000000) (23860317769/5000000000) hT hI13 (by norm_num)
  have e3 := icmul (-3284904207/2000000000) (-885872013/625000000) (((13:ℕ)):ℝ) (by positivity) hr13 (by norm_num)
  have hPR : (2996835861/10000000000) ≤ PRe 13 σ t ∧ PRe 13 σ t ≤ (33717087689/10000000000) := iadd (2996835861/10000000000) (33717087689/10000000000) (iadd (606917403/312500000) (47891039897/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-751909233/1000000000) (4223951473/2000000000) hT hS13 (by norm_num)
  have f2 := imul_py (-1081487491/10000000000) (-203334903/5000000000) hM hI13 (by norm_num)
  have f3 := icmul (-8082314097/5000000000) (-3479350433/2500000000) (((13:ℕ)):ℝ) (by positivity) hi13 (by norm_num)
  have hPI : (850622401/1250000000) ≤ PIm 13 σ t ∧ PIm 13 σ t ≤ (767317461/200000000) := isub (850622401/1250000000) (767317461/200000000) (isub (-1778105631/2500000000) (2775155607/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (11/16) ≤ σ ∧ σ ≤ (23/32) := ⟨h1, h2⟩
  have h2s : (3/8) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (76662001/2500000000) (197410109/5000000000) hM hr13 (by norm_num)
  have u2 := imul_px (-17145774497/10000000000) (-14733919967/10000000000) hT hi13 (by norm_num)
  have hY := iadd (-16839126493/10000000000) (-14339099749/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4355360521/2500000000) (-1500552197/1000000000) hT hr13 (by norm_num)
  have v2 := imul_nx (301097633/10000000000) (194286397/5000000000) hM hi13 (by norm_num)
  have hYI := isub (-8905007439/5000000000) (-15306619603/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-115/512) (-99/512) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-47590713501/250000000) (-1896051416397/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (51610107421/10000000000) (30163574219/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (25840905923/1250000000) (6012728269/250000000) hw hr13 (by norm_num)
  have g2 := imul_px (-7501276343/10000000000) (-5525219987/10000000000) hwi hi13 (by norm_num)
  have hZ := iadd (199225971041/10000000000) (234983910773/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-476367557/625000000) (-2813535369/5000000000) hwi hr13 (by norm_num)
  have g4 := imul_nx (25373181987/1250000000) (236703442841/10000000000) hw hi13 (by norm_num)
  have hZI := isub (-244325323753/10000000000) (-104306263317/5000000000) g3 g4 (by norm_num)
  have hPR2 : (2860868823/2500000000) ≤ PRe2 13 σ t ∧ PRe2 13 σ t ≤ (43642958057/10000000000) := PRe2_encl 13 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (3223025259/2500000000) ≤ PIm2 13 σ t ∧ PIm2 13 σ t ≤ (45933620703/10000000000) := PIm2_encl 13 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2860868823/2500000000)^2 ≤ PRe2 13 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (3223025259/2500000000)^2 ≤ PIm2 13 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 13 σ t (11/16) (23/32) (1765/128) (2876631/16777216) (2860868823/2500000000) (3223025259/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp13.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (7033/512) ≤ t) (h4 : t ≤ (14093/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7033/512) ≤ t ∧ t ≤ (14093/1024) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2r : (2437452060435772731/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4884261607821916781/512000000000000000) := imul_nn (2437452060435772731/256000000000000000) (4884261607821916781/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (848757/262144) (853643/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (3325/1024) (2443/262144) (by norm_num) hx2
  have hc2r : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9934180469/10000000000) := cos_encl2 _ (3325/1024) (isub (-4977117721/5000000000) (-9934180469/10000000000) (imul_py (-9944423873/10000000000) (-4971996019/5000000000) pt66.1 hd2.1 (by norm_num)) (imul_nx (-9811569/10000000000) (9811569/10000000000) pt66.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-960101007/10000000000) := sin_encl2 _ (3325/1024) (iadd (-45819879/400000000) (-960101007/10000000000) (imul_py (-1052821851/10000000000) (-1052776131/10000000000) pt66.2 hd2.1 (by norm_num)) (imul_nx (-23168781/2500000000) (23168781/2500000000) pt66.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4977117721/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9934180469/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-45819879/400000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-960101007/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6048430521/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-2953448837/5000000000) := imul_px (-6048430521/10000000000) (-2953448837/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-696031243/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-570879341/10000000000) := imul_px (-696031243/10000000000) (-570879341/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3951569479/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (2046551163/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-696031243/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-570879341/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3r : (3863270113098131437/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15482742984212202907/1024000000000000000) := imul_nn (3863270113098131437/256000000000000000) (15482742984212202907/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1323579/524288) (1338821/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (325/128) (7621/524288) (by norm_num) hx3
  have hc3r : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1019474229/1250000000) := cos_encl2 _ (325/128) (isub (-32505557/39062500) (-1019474229/1250000000) (imul_py (-329561737/400000000) (-8238172999/10000000000) pt67.1 hd3.1 (by norm_num)) (imul_px (-82379167/10000000000) (82379167/10000000000) pt67.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893525421/5000000000) := sin_encl2 _ (325/128) (iadd (221877129/400000000) (2893525421/5000000000) (imul_nn (5666690169/10000000000) (2833644449/5000000000) pt67.2 hd3.1 (by norm_num)) (imul_nx (-14970243/1250000000) (14970243/1250000000) pt67.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-32505557/39062500) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1019474229/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (221877129/400000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2893525421/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-236127649/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-3577874973/10000000000) := imul_px (-236127649/625000000) (-3577874973/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (152086787/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (65685053/250000000) := imul_nn (152086787/625000000) (65685053/250000000) hp3 hs3 (by norm_num)
  have hS3 : (34705419/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (515227353/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1737357349/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2056522779/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4r : (4874904120874815807/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (976852321563757627/51200000000000000) := imul_nn (4874904120874815807/256000000000000000) (976852321563757627/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (202413/1048576) (240979/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (433/2048) (19283/1048576) (by norm_num) hx4
  have hc4r : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4907959289/5000000000) := cos_encl2 _ (433/2048) (isub (9737082219/10000000000) (4907959289/5000000000) (imul_nn (9775673771/10000000000) (4888663513/5000000000) pt68.1 hd4.1 (by norm_num)) (imul_px (-602993/156250000) (602993/156250000) pt68.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1139171793/5000000000) := sin_encl2 _ (433/2048) (iadd (1918384483/10000000000) (1139171793/5000000000) (imul_nn (524546653/2500000000) (2098541457/10000000000) pt68.2 hd4.1 (by norm_num)) (imul_px (-179802129/10000000000) (179802129/10000000000) pt68.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9737082219/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4907959289/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1918384483/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1139171793/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (3442576923/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1812051291/5000000000) := imul_nn (3442576923/10000000000) (1812051291/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (4239069/62500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (420589821/5000000000) := imul_nn (4239069/62500000) (420589821/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (1808052009/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (827865987/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2415608389/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (2897702421/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5r : (11319176838142463511/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2268180849994631407/102400000000000000) := imul_nn (11319176838142463511/512000000000000000) (2268180849994631407/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3416199/1048576) (3460985/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1679/512) (22393/1048576) (by norm_num) hx5
  have hc5r : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1974752797/2000000000) := cos_encl2 _ (1679/512) (isub (-9934652217/10000000000) (-1974752797/2000000000) (imul_py (-4952668733/5000000000) (-618942421/625000000) pt69.1 hd5.1 (by norm_num)) (imul_nx (-29314751/10000000000) (29314751/10000000000) pt69.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4534557/39062500) := sin_encl2 _ (1679/512) (iadd (-316845807/2000000000) (-4534557/39062500) (imul_py (-1372694323/10000000000) (-171547663/1250000000) pt69.2 hd5.1 (by norm_num)) (imul_nx (-26441839/1250000000) (26441839/1250000000) pt69.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9934652217/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1974752797/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-316845807/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4534557/39062500) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1562205577/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2952942481/10000000000) := imul_px (-1562205577/5000000000) (-2952942481/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-498234137/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-173586953/5000000000) := imul_px (-498234137/10000000000) (-173586953/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (7682701/156250000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (593193727/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (479343563/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (510105703/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp49 rp50 h1 h2
  have hx6r : (12601444347074341993/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5050253239968704377/204800000000000000) := imul_nn (12601444347074341993/512000000000000000) (5050253239968704377/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6042291/1048576) (6092109/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (5925/1024) (24909/1048576) (by norm_num) hx6
  have hc6r : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (8903191499/10000000000) := cos_encl2 _ (5925/1024) (isub (8674165551/10000000000) (8903191499/10000000000) (imul_nn (8787438479/10000000000) (8789918571/10000000000) pt70.1 hd6.1 (by norm_num)) (imul_nx (-3539779/312500000) (3539779/312500000) pt70.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2279108619/5000000000) := sin_encl2 _ (5925/1024) (iadd (-4977172969/10000000000) (-2279108619/5000000000) (imul_py (-2384183903/5000000000) (-4767022401/10000000000) pt70.2 hd6.1 (by norm_num)) (imul_px (-208805163/10000000000) (208805163/10000000000) pt70.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (8674165551/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (8903191499/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4977172969/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2279108619/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (2262632407/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (245612101/1000000000) := imul_nn (2262632407/10000000000) (245612101/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1373051349/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-297249631/2500000000) := imul_px (-1373051349/10000000000) (-297249631/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2754325271/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (227656779/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (544322903/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1361529991/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7r : (13685586078299447507/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6855927932662270743/256000000000000000) := imul_nn (13685586078299447507/512000000000000000) (6855927932662270743/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (837227/524288) (864149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3323/2048) (13461/524288) (by norm_num) hx7
  have hc7r : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-260816701/10000000000) := cos_encl2 _ (3323/2048) (isub (-386897937/5000000000) (-260816701/10000000000) (imul_py (-258695777/5000000000) (-517221021/10000000000) pt71.1 hd7.1 (by norm_num)) (imul_px (-1602527/62500000) (1602527/62500000) pt71.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1999978053/2000000000) := sin_encl2 _ (3323/2048) (iadd (4985015413/5000000000) (1999978053/2000000000) (imul_nn (9983314761/10000000000) (998660633/1000000000) pt71.2 hd7.1 (by norm_num)) (imul_nx (-2656787/2000000000) (2656787/2000000000) pt71.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-386897937/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-260816701/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4985015413/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1999978053/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-11942423/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-60605437/10000000000) := imul_px (-11942423/625000000) (-60605437/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (579178863/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (617335519/2500000000) := imul_nn (579178863/2500000000) (617335519/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (2563246503/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (3581903027/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (572207671/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (3830872067/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp55 rp56 h1 h2
  have hx8r : (14624712362627710733/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29305569646906485611/1024000000000000000) := imul_nn (14624712362627710733/512000000000000000) (29305569646906485611/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (449709/131072) (456915/131072) hx8r (by norm_num)
  have hd8 := dtrig _ (7083/2048) (3603/131072) (by norm_num) hx8
  have hc8r : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1882559501/2000000000) := cos_encl2 _ (7083/2048) (isub (-9587711277/10000000000) (-1882559501/2000000000) (imul_py (-4751024699/5000000000) (-1187307423/1250000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-85661879/10000000000) (85661879/10000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1426940247/5000000000) := sin_encl2 _ (7083/2048) (iadd (-3377455997/10000000000) (-1426940247/5000000000) (imul_py (-311625693/1000000000) (-3115079561/10000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-261199067/10000000000) (261199067/10000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9587711277/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1882559501/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-3377455997/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1426940247/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-430179071/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-989397843/5000000000) := imul_px (-430179071/2000000000) (-989397843/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-189423581/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-119990819/2000000000) := imul_px (-189423581/2500000000) (-119990819/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (103087787/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1603107341/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2103344031/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (807729493/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp58 rp59 h1 h2
  have hx9r : (3863270113099763093/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (30965485968411905323/1024000000000000000) := imul_nn (3863270113099763093/128000000000000000) (30965485968411905323/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1323579/262144) (1338821/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (325/64) (7621/262144) (by norm_num) hx9
  have hc9r : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1923928763/5000000000) := cos_encl2 _ (325/64) (isub (3303365777/10000000000) (1923928763/5000000000) (imul_nn (3574855991/10000000000) (223522957/625000000) pt73.1 hd9.1 (by norm_num)) (imul_nx (-135745107/5000000000) (135745107/5000000000) pt73.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2307672511/2500000000) := sin_encl2 _ (325/64) (iadd (-9442579329/10000000000) (-2307672511/2500000000) (imul_py (-1867721573/2000000000) (-2333665377/2500000000) pt73.2 hd9.1 (by norm_num)) (imul_px (-12996433/1250000000) (12996433/1250000000) pt73.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3303365777/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1923928763/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-9442579329/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2307672511/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (635732503/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (793153933/10000000000) := imul_nn (635732503/10000000000) (793153933/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-973193379/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-444111407/2500000000) := imul_px (-973193379/5000000000) (-444111407/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (1048083651/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (1198130637/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (156957273/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (181809043/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10r : (1619408095902054263/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16225165857788830617/512000000000000000) := imul_nn (1619408095902054263/51200000000000000) (16225165857788830617/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (223487/1048576) (287489/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (499/2048) (32001/1048576) (by norm_num) hx10
  have hc10r : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (391130353/400000000) := cos_encl2 _ (499/2048) (isub (9626488349/10000000000) (391130353/400000000) (imul_nn (9700113909/10000000000) (1940926653/2000000000) pt74.1 hd10.1 (by norm_num)) (imul_px (-1840639/250000000) (1840639/250000000) pt74.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (677164523/2500000000) := sin_encl2 _ (499/2048) (iadd (2115192301/10000000000) (677164523/2500000000) (imul_nn (120568173/500000000) (2412486933/10000000000) pt74.2 hd10.1 (by norm_num)) (imul_px (-296171159/10000000000) (296171159/10000000000) pt74.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9626488349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (391130353/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2115192301/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (677164523/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (106991063/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (93429049/500000000) := imul_nn (106991063/625000000) (93429049/500000000) hp10 hc10 (by norm_num)
  have hi10 : (376139941/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (103522459/2000000000) := imul_nn (376139941/10000000000) (103522459/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (2759940659/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (2132421127/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (266548607/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1972084639/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have e1 := imul_py (-299871721/2500000000) (-172496291/2500000000) hM hS10 (by norm_num)
  have e2 := imul_nn (3661399127/5000000000) (13570600009/5000000000) hT hI10 (by norm_num)
  have e3 := icmul (106991063/62500000) (93429049/50000000) (((10:ℕ)):ℝ) (by positivity) hr10 (by norm_num)
  have hPR : (464837629/200000000) ≤ PRe 10 σ t ∧ PRe 10 σ t ≤ (22568512327/5000000000) := iadd (464837629/200000000) (22568512327/5000000000) (iadd (612331137/1000000000) (13225607427/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (37911450497/10000000000) (29347862249/5000000000) hT hS10 (by norm_num)
  have f2 := imul_py (-110929761/2000000000) (-133274303/10000000000) hM hI10 (by norm_num)
  have f3 := icmul (376139941/1000000000) (103522459/200000000) (((10:ℕ)):ℝ) (by positivity) hi10 (by norm_num)
  have hPI : (657372037/200000000) ≤ PIm 10 σ t ∧ PIm 10 σ t ≤ (55488973893/10000000000) := isub (657372037/200000000) (55488973893/10000000000) (isub (23777953/6250000) (59250373303/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-525538401/10000000000) (-106991063/2500000000) hM hr10 (by norm_num)
  have u2 := imul_nn (103335633/200000000) (7123740307/10000000000) hT hi10 (by norm_num)
  have hY := iadd (4641243249/10000000000) (1339155211/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5878657391/2500000000) (5143342139/2000000000) hT hr10 (by norm_num)
  have v2 := imul_py (-72789229/5000000000) (-18806997/2000000000) hM hi10 (by norm_num)
  have hYI := isub (23608664549/10000000000) (25862289153/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-118514199853/625000000) (-118041498661/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (30048217773/5000000000) (68813476563/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-354325407529/10000000000) (-80828066687/2500000000) hw hr10 (by norm_num)
  have g2 := imul_nn (565116743/2500000000) (1780935077/5000000000) hwi hi10 (by norm_num)
  have hZ := iadd (-352064940557/10000000000) (-159875198297/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (5143825217/5000000000) (3214588837/2500000000) hwi hr10 (by norm_num)
  have g4 := imul_py (-49075525581/5000000000) (-71040195747/10000000000) hw hi10 (by norm_num)
  have hZI := isub (81327846181/10000000000) (11100940651/1000000000) g3 g4 (by norm_num)
  have hPR2 : (16960118917/10000000000) ≤ PRe2 10 σ t ∧ PRe2 10 σ t ≤ (5018977049/1250000000) := PRe2_encl 10 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5153797331/2500000000) ≤ PIm2 10 σ t ∧ PIm2 10 σ t ≤ (44609720007/10000000000) := PIm2_encl 10 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (16960118917/10000000000)^2 ≤ PRe2 10 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5153797331/2500000000)^2 ≤ PIm2 10 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 10 σ t (23/32) (3/4) (14093/1024) (1603025/8388608) (16960118917/10000000000) (5153797331/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp10.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (23/32) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (14093/1024) ≤ t) (h4 : t ≤ (1765/128)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14093/1024) ≤ t ∧ t ≤ (1765/128) := ⟨h3, h4⟩
  have hM : (-9/32) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2548559/4194304) := rpow_mid 2 (by norm_num) rp37 rp38 h1 h2
  have hx2r : (4884261607809092151/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (122340477368987201/12800000000000000) := imul_nn (4884261607809092151/512000000000000000) (122340477368987201/12800000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3414569/1048576) (3433943/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (209/64) (9687/1048576) (by norm_num) hx2
  have hc2r : (-3973843/4000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1982265189/2000000000) := cos_encl2 _ (209/64) (isub (-3973843/4000000) (-1982265189/2000000000) (imul_py (-9923178447/10000000000) (-4961377499/5000000000) pt78.1 hd2.1 (by norm_num)) (imul_nx (-11429053/10000000000) (11429053/10000000000) pt78.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1328818451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1145420187/10000000000) := sin_encl2 _ (209/64) (iadd (-1328818451/10000000000) (-1145420187/10000000000) (imul_py (-309286429/2500000000) (-618546461/5000000000) pt78.2 hd2.1 (by norm_num)) (imul_nx (-18334547/2000000000) (18334547/2000000000) pt78.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-3973843/4000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1982265189/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1328818451/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1145420187/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1509126029/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-736663537/1250000000) := imul_px (-1509126029/2500000000) (-736663537/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-403710869/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-681070759/10000000000) := imul_px (-403710869/5000000000) (-681070759/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (990873971/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (513336463/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-403710869/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-681070759/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (7360017/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (7617091/16777216) := rpow_mid 3 (by norm_num) rp40 rp41 h1 h2
  have hx3r : (7741371492093269777/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (387810137900156647/25600000000000000) := imul_nn (7741371492093269777/512000000000000000) (387810137900156647/25600000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (334663/131072) (338489/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (5259/2048) (1913/131072) (by norm_num) hx3
  have hc3r : (-8478084979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8318758011/10000000000) := cos_encl2 _ (5259/2048) (isub (-8478084979/10000000000) (-8318758011/10000000000) (imul_py (-8398868767/10000000000) (-8397974223/10000000000) pt79.1 hd3.1 (by norm_num)) (imul_px (-19804053/2500000000) (19804053/2500000000) pt79.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1060891011/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1387549163/2500000000) := sin_encl2 _ (5259/2048) (iadd (1060891011/2000000000) (1387549163/2500000000) (imul_nn (1356759203/2500000000) (1085522979/2000000000) pt79.2 hd3.1 (by norm_num)) (imul_nx (-122581757/10000000000) (122581757/10000000000) pt79.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8478084979/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8318758011/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1060891011/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1387549163/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1924584651/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-912341481/2500000000) := imul_px (-1924584651/5000000000) (-912341481/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (2327017747/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2519867001/10000000000) := imul_nn (2327017747/10000000000) (2519867001/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (57163291/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (22866289/500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1519596009/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (919398121/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (5931639/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (1548565/4194304) := rpow_mid 4 (by norm_num) rp43 rp44 h1 h2
  have hx4r : (9768523215624737547/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (24468095473781767/1280000000000000) := imul_nn (9768523215624737547/512000000000000000) (24468095473781767/1280000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (240741/1048576) (279451/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (127/512) (19355/1048576) (by norm_num) hx4
  have hc4r : (9646969089/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4869627589/5000000000) := cos_encl2 _ (127/512) (isub (9646969089/10000000000) (4869627589/5000000000) (imul_nn (1211535803/1250000000) (9693937843/10000000000) pt80.1 hd4.1 (by norm_num)) (imul_px (-9063467/2000000000) (9063467/2000000000) pt80.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (455151663/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (164627817/625000000) := sin_encl2 _ (127/512) (iadd (455151663/2000000000) (164627817/625000000) (imul_nn (613673143/2500000000) (491022163/2000000000) pt80.2 hd4.1 (by norm_num)) (imul_px (-178934257/10000000000) (178934257/10000000000) pt80.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9646969089/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4869627589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (455151663/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (164627817/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1705358567/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (3595797943/10000000000) := imul_nn (1705358567/5000000000) (3595797943/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (160920343/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (486253501/5000000000) := imul_nn (160920343/2000000000) (486253501/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (881260929/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (4053123723/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (581049431/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (702825811/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (5017555/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1319093/4194304) := rpow_mid 5 (by norm_num) rp46 rp47 h1 h2
  have hx5r : (22681808499920622531/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (56813158308955147/2560000000000000) := imul_nn (22681808499920622531/1024000000000000000) (56813158308955147/2560000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1730395/524288) (1752741/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6803/2048) (11173/524288) (by norm_num) hx5
  have hc5r : (-9876297479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9797680751/10000000000) := cos_encl2 _ (6803/2048) (isub (-9876297479/10000000000) (-9797680751/10000000000) (imul_py (-9838106111/10000000000) (-9835872119/10000000000) pt81.1 hd5.1 (by norm_num)) (imul_nx (-4773921/1250000000) (4773921/1250000000) pt81.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2001770741/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1582047847/10000000000) := sin_encl2 _ (6803/2048) (iadd (-2001770741/10000000000) (-1582047847/10000000000) (imul_py (-1792112767/10000000000) (-1791705821/10000000000) pt81.2 hd5.1 (by norm_num)) (imul_nx (-104828987/5000000000) (104828987/5000000000) pt81.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9876297479/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9797680751/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2001770741/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1582047847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1553029403/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-29301883/100000000) := imul_px (-1553029403/5000000000) (-29301883/100000000) hp5 hc5 (by norm_num)
  have hi5 : (-629549449/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-47314239/1000000000) := imul_px (-629549449/10000000000) (-47314239/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (41898491/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (1122935423/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (67785931/400000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1169080427/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (4376291/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (2314163/8388608) := rpow_mid 6 (by norm_num) rp49 rp50 h1 h2
  have hx6r : (25251266199817816253/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (126498218527563517/5120000000000000) := imul_nn (25251266199817816253/1024000000000000000) (126498218527563517/5120000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (380755/65536) (383853/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (11947/2048) (1549/65536) (by norm_num) hx6
  have hc6r : (4450282559/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108564119/10000000000) := cos_encl2 _ (11947/2048) (isub (4450282559/5000000000) (9108564119/10000000000) (imul_nn (9003306833/10000000000) (2251455601/2500000000) pt82.1 hd6.1 (by norm_num)) (imul_nx (-20548343/2000000000) (20548343/2000000000) pt82.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4559717059/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4132782071/10000000000) := sin_encl2 _ (11947/2048) (iadd (-4559717059/10000000000) (-4132782071/10000000000) (imul_py (-4346856663/10000000000) (-4345642467/10000000000) pt82.2 hd6.1 (by norm_num)) (imul_px (-53215099/2500000000) (53215099/2500000000) pt82.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4450282559/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9108564119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4559717059/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-4132782071/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (580422029/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (2512777099/10000000000) := imul_nn (580422029/2500000000) (2512777099/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1257887901/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-539012461/5000000000) := imul_px (-1257887901/10000000000) (-539012461/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1370336513/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1817856261/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (218380187/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (315033983/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (3898487/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2071457/8388608) := rpow_mid 7 (by norm_num) rp52 rp53 h1 h2
  have hx7r : (27423711730623363247/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (171726570654210003/6400000000000000) := imul_nn (27423711730623363247/1024000000000000000) (171726570654210003/6400000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (864087/524288) (891049/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (857/512) (13481/524288) (by norm_num) hx7
  have hc7r : (-1284262141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-772389961/10000000000) := cos_encl2 _ (857/512) (isub (-1284262141/10000000000) (-772389961/10000000000) (imul_py (-1028496051/10000000000) (-1028156051/10000000000) pt83.1 hd7.1 (by norm_num)) (imul_px (-25576609/1000000000) (25576609/1000000000) pt83.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4958617621/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4986707433/5000000000) := sin_encl2 _ (857/512) (iadd (4958617621/5000000000) (4986707433/5000000000) (imul_nn (9943680927/10000000000) (9946969181/10000000000) pt83.2 hd7.1 (by norm_num)) (imul_nx (-5289137/2000000000) (5289137/2000000000) pt83.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1284262141/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-772389961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4958617621/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4986707433/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-63426347/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-89739329/5000000000) := imul_px (-63426347/2000000000) (-89739329/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (576111863/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (2462804323/10000000000) := imul_nn (576111863/2500000000) (2462804323/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (2423541291/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (432029233/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1370603913/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (744588051/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (3526973/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 8 (by norm_num) rp55 rp56 h1 h2
  have hx8r : (29305569646880751793/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (734042864213296631/25600000000000000) := imul_nn (29305569646880751793/1024000000000000000) (734042864213296631/25600000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (913717/262144) (928203/262144) hx8r (by norm_num)
  have hd8 := dtrig _ (7195/2048) (7243/262144) (by norm_num) hx8
  have hc8r : (-4708916043/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9213628529/10000000000) := cos_encl2 _ (7195/2048) (isub (-4708916043/5000000000) (-9213628529/10000000000) (imul_py (-372700343/400000000) (-232848801/250000000) pt84.1 hd8.1 (by norm_num)) (imul_nx (-100323511/10000000000) (100323511/10000000000) pt84.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1944211947/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3372155159/10000000000) := sin_encl2 _ (7195/2048) (iadd (-1944211947/5000000000) (-3372155159/10000000000) (imul_py (-907745627/2500000000) (-725919309/2000000000) pt84.2 hd8.1 (by norm_num)) (imul_nx (-128720693/5000000000) (128720693/5000000000) pt84.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-4708916043/5000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9213628529/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1944211947/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3372155159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1056392433/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1936925593/10000000000) := imul_px (-1056392433/5000000000) (-1936925593/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-436162117/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-354453927/5000000000) := imul_px (-436162117/5000000000) (-354453927/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (12430257/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (1519308271/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (233610449/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3014032401/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (1614387/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (1729133/8388608) := rpow_mid 9 (by norm_num) rp58 rp59 h1 h2
  have hx9r : (7741371492096539353/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (775620275800000183/25600000000000000) := imul_nn (7741371492096539353/256000000000000000) (775620275800000183/25600000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5354609/1048576) (5415823/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5259/1024) (30607/1048576) (by norm_num) hx9
  have hc9r : (1920163639/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (874864249/2000000000) := cos_encl2 _ (5259/1024) (isub (1920163639/5000000000) (874864249/2000000000) (imul_nn (410644921/1000000000) (4108199313/10000000000) pt85.1 hd9.1 (by norm_num)) (imul_nx (-66530483/2500000000) (66530483/2500000000) pt85.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2309269931/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8993366429/10000000000) := sin_encl2 _ (5259/1024) (iadd (-2309269931/2500000000) (-8993366429/10000000000) (imul_py (-9117165043/10000000000) (-911328111/1000000000) pt85.2 hd9.1 (by norm_num)) (imul_px (-119914681/10000000000) (119914681/10000000000) pt85.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1920163639/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (874864249/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2309269931/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8993366429/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (147814141/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (112709153/1250000000) := imul_nn (147814141/2000000000) (112709153/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-476006847/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-346154543/2000000000) := imul_px (-476006847/2500000000) (-346154543/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (104982713/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (484196299/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-8785949/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (641629843/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2983455/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (1603025/8388608) := rpow_mid 10 (by norm_num) rp61 rp62 h1 h2
  have hx10r : (3245033171555189923/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (406406268913606557/12800000000000000) := imul_nn (3245033171555189923/102400000000000000) (406406268913606557/12800000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (143565/524288) (175411/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (623/2048) (15923/524288) (by norm_num) hx10
  have hc10r : (9445501833/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1203980041/1250000000) := cos_encl2 _ (623/2048) (isub (9445501833/10000000000) (1203980041/1250000000) (imul_nn (4768235501/5000000000) (9540871159/10000000000) pt86.1 hd10.1 (by norm_num)) (imul_px (-90969169/10000000000) (90969169/10000000000) pt86.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (2704148109/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (25664497/78125000) := sin_encl2 _ (623/2048) (iadd (2704148109/10000000000) (25664497/78125000) (imul_nn (1496955581/5000000000) (2995292563/10000000000) pt86.2 hd10.1 (by norm_num)) (imul_px (-289763053/10000000000) (289763053/10000000000) pt86.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9445501833/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1203980041/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (2704148109/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (25664497/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1679672579/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (460150267/2500000000) := imul_nn (1679672579/10000000000) (460150267/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (240436321/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (156939813/2500000000) := imul_nn (240436321/5000000000) (156939813/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2729499709/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (4261582563/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (222864423/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (955509469/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1388817/8388608) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (187111/1048576) := rpow_mid 11 (by norm_num) rp64 rp65 h1 h2
  have hx11r : (16896769039767118681/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (846457031298139839/25600000000000000) := imul_nn (16896769039767118681/512000000000000000) (846457031298139839/25600000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1662587/1048576) (1728901/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (207/128) (33157/1048576) (by norm_num) hx11
  have hc11r : (-779614941/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-147643911/10000000000) := cos_encl2 _ (207/128) (isub (-779614941/10000000000) (-147643911/10000000000) (imul_py (-9274907/200000000) (-231756751/5000000000) pt87.1 hd11.1 (by norm_num)) (imul_px (-315869591/10000000000) (315869591/10000000000) pt87.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (623098943/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500976327/2500000000) := sin_encl2 _ (207/128) (iadd (623098943/625000000) (2500976327/2500000000) (imul_nn (9984247171/10000000000) (399569649/400000000) pt87.2 hd11.1 (by norm_num)) (imul_nx (-14664083/10000000000) (14664083/10000000000) pt87.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-779614941/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-147643911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (623098943/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2500976327/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-69558397/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-24443909/10000000000) := imul_px (-69558397/5000000000) (-24443909/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (825281529/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (71405057/400000000) := imul_nn (825281529/5000000000) (71405057/400000000) hp11 hs11 (by norm_num)
  have hS11 : (518076583/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2118569327/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (32754561/156250000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (3696145363/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have e1 := imul_py (-1191695247/10000000000) (-40474733/625000000) hM hS11 (by norm_num)
  have e2 := imul_nn (721265669/250000000) (2548318971/500000000) hT hI11 (by norm_num)
  have e3 := icmul (-765142367/5000000000) (-268882999/10000000000) (((11:ℕ)):ℝ) (by positivity) hr11 (by norm_num)
  have hPR : (26128646779/10000000000) ≤ PRe 11 σ t ∧ PRe 11 σ t ≤ (50049900693/10000000000) := iadd (26128646779/10000000000) (50049900693/10000000000) (iadd (27658931513/10000000000) (12579695923/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (35650650801/10000000000) (29213084861/5000000000) hT hS11 (by norm_num)
  have f2 := imul_py (-259885221/2500000000) (-32754561/625000000) hM hI11 (by norm_num)
  have f3 := icmul (9078096819/5000000000) (785455627/400000000) (((11:ℕ)):ℝ) (by positivity) hi11 (by norm_num)
  have hPI : (8269166551/5000000000) ≤ PIm 11 σ t ∧ PIm 11 σ t ≤ (5163689621/1250000000) := isub (8269166551/5000000000) (5163689621/1250000000) (isub (36174723777/10000000000) (29732855303/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (23/32) ≤ σ ∧ σ ≤ (3/4) := ⟨h1, h2⟩
  have h2s : (7/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/2) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (6110977/10000000000) (39126599/10000000000) hM hr11 (by norm_num)
  have u2 := imul_nn (22716196461/10000000000) (4923043969/2000000000) hT hi11 (by norm_num)
  have hY := iadd (11361153719/5000000000) (6163586611/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-239786271/1250000000) (-336414071/10000000000) hT hr11 (by norm_num)
  have v2 := imul_py (-62758351/1250000000) (-103160191/2500000000) hM hi11 (by norm_num)
  have hYI := isub (-376412351/2500000000) (165652737/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-27/128) (-23/128) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-190349182129/1000000000) (-1895914697647/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (7526473999/1250000000) (1765/256) hT h2s (by norm_num)
  have g1 := imul_nx (2317178317/5000000000) (26480767959/10000000000) hw hr11 (by norm_num)
  have g2 := imul_nn (9938335951/10000000000) (12307609923/10000000000) hwi hi11 (by norm_num)
  have hZ := iadd (2914538517/2000000000) (19394188941/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-239786271/2500000000) (-36795289/2500000000) hwi hr11 (by norm_num)
  have g4 := imul_py (-84949338749/2500000000) (-62586535221/2000000000) hw hi11 (by norm_num)
  have hZI := isub (311973531021/10000000000) (4245627173/125000000) g3 g4 (by norm_num)
  have hPR2 : (13911872743/10000000000) ≤ PRe2 11 σ t ∧ PRe2 11 σ t ≤ (19491299161/5000000000) := PRe2_encl 11 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (9409471287/5000000000) ≤ PIm2 11 σ t ∧ PIm2 11 σ t ≤ (5579431131/1250000000) := PIm2_encl 11 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13911872743/10000000000)^2 ≤ PRe2 11 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (9409471287/5000000000)^2 ≤ PIm2 11 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 11 σ t (23/32) (3/4) (1765/128) (187111/1048576) (13911872743/10000000000) (9409471287/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp11.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (28267/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (28267/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9796595676456547339/1024000000000000000) := imul_nn (122340477368665971/12800000000000000) (9796595676456547339/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433733/1048576) (3443451/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1679/512) (4859/1048576) (by norm_num) hx2
  have hc2r : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4949435091/5000000000) := cos_encl2 _ (1679/512) (isub (-12389623/12500000) (-4949435091/5000000000) (imul_py (-4952668733/5000000000) (-2476307779/2500000000) pt69.1 hd2.1 (by norm_num)) (imul_nx (-3180467/5000000000) (3180467/5000000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-663389603/5000000000) := sin_encl2 _ (1679/512) (iadd (-1418594701/10000000000) (-663389603/5000000000) (imul_py (-1372694323/10000000000) (-42896237/312500000) pt69.2 hd2.1 (by norm_num)) (imul_nx (-22950189/5000000000) (22950189/5000000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4949435091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-663389603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1401726161/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6961755027/10000000000) := imul_px (-1401726161/2000000000) (-6961755027/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-100309817/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-933107681/10000000000) := imul_px (-100309817/1000000000) (-933107681/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (598273839/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3038244973/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-100309817/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-933107681/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31054473563806594733/2048000000000000000) := imul_nn (193905068949756917/12800000000000000) (31054473563806594733/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2723389/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (663/256) (7741/1048576) (by norm_num) hx3
  have hc3r : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059645249/1250000000) := cos_encl2 _ (663/256) (isub (-534674233/625000000) (-1059645249/1250000000) (imul_py (-2129022723/2500000000) (-2128964707/2500000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-9674209/2500000000) (9674209/2500000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (21218573/40000000) := sin_encl2 _ (663/256) (iadd (5178762153/10000000000) (21218573/40000000) (imul_nn (2620815641/5000000000) (5241774121/10000000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-62869129/10000000000) (62869129/10000000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1059645249/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (21218573/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4939110439/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2426231611/5000000000) := imul_px (-4939110439/10000000000) (-2426231611/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (592881271/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1531319051/5000000000) := imul_nn (592881271/2000000000) (1531319051/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-486935311/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1814218249/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (392261637/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2129530421/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1959319135290054413/102400000000000000) := imul_nn (244680954737496087/12800000000000000) (1959319135290054413/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (279069/1048576) (298467/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (141/512) (9699/1048576) (by norm_num) hx4
  have hc4r : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9648342527/10000000000) := cos_encl2 _ (141/512) (isub (9597626831/10000000000) (9648342527/10000000000) (imul_nn (4811389423/5000000000) (601449407/625000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-5030403/2000000000) (5030403/2000000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808240139/10000000000) := sin_encl2 _ (141/512) (iadd (2630100807/10000000000) (2808240139/10000000000) (imul_nn (271911231/1000000000) (679807159/2500000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-89011503/10000000000) (89011503/10000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9648342527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2808240139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2373559751/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2412086207/5000000000) := imul_nn (2373559751/5000000000) (2412086207/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (65044219/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (280824081/2000000000) := imul_nn (65044219/500000000) (280824081/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1399689129/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (601990833/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (652438513/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1766825413/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4549398147079986233/204800000000000000) := imul_nn (568131583088907951/25600000000000000) (4549398147079986233/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3505101/1048576) (3527731/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1717/512) (11315/1048576) (by norm_num) hx5
  have hc5r : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-975301581/1000000000) := cos_encl2 _ (1717/512) (isub (-979897989/1000000000) (-975301581/1000000000) (imul_py (-9776282443/10000000000) (-9775713257/10000000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-22697447/10000000000) (22697447/10000000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499446443/2500000000) := sin_encl2 _ (1717/512) (iadd (-110444827/500000000) (-499446443/2500000000) (imul_py (-525850597/2500000000) (-525819981/2500000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-13186769/1250000000) (13186769/1250000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-975301581/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-499446443/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4382238729/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4307180829/10000000000) := imul_px (-4382238729/10000000000) (-4307180829/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-987848947/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-882273211/10000000000) := imul_px (-987848947/10000000000) (-882273211/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1582860471/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-162153333/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1137171809/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (530275523/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10129532983338917663/409600000000000000) := imul_nn (632491092637173713/25600000000000000) (10129532983338917663/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6166839/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3005/512) (12599/1048576) (by norm_num) hx6
  have hc6r : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9203350363/10000000000) := cos_encl2 _ (3005/512) (isub (284562823/312500000) (9203350363/10000000000) (imul_nn (366173997/400000000) (4577505387/5000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-48339589/10000000000) (48339589/10000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-782572839/2000000000) := sin_encl2 _ (3005/512) (iadd (-4133155789/10000000000) (-782572839/2000000000) (imul_py (-4023155197/10000000000) (-4022864787/10000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-6875037/625000000) (6875037/625000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9203350363/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-782572839/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1832917987/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3757253287/10000000000) := imul_nn (1832917987/5000000000) (3757253287/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-84367717/500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1575214369/10000000000) := imul_px (-84367717/500000000) (-1575214369/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2082975503/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2460026623/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (293494639/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (538081623/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13751260545842929617/512000000000000000) := imul_nn (686906282616195787/25600000000000000) (13751260545842929617/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1782089/1048576) (1809079/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3507/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-160475667/1250000000) := cos_encl2 _ (3507/2048) (isub (-307748507/2000000000) (-160475667/1250000000) (imul_py (-1411332377/10000000000) (-705607747/5000000000) pt108.1 hd7.1 (by norm_num)) (imul_px (-63705079/5000000000) (63705079/5000000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4959034861/5000000000) := sin_encl2 _ (3507/2048) (iadd (9880922617/10000000000) (4959034861/5000000000) (imul_nn (1237385779/1250000000) (9899906107/10000000000) pt108.2 hd7.1 (by norm_num)) (imul_nx (-3632723/2000000000) (3632723/2000000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-160475667/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4959034861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-72698779/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-477911713/10000000000) := imul_px (-72698779/1250000000) (-477911713/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1839145129/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3748679413/10000000000) := imul_nn (1839145129/5000000000) (3748679413/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1501385271/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (198211491/1000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (266579971/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4824842659/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58779574058689110109/2048000000000000000) := imul_nn (734042864212652053/25600000000000000) (58779574058689110109/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3741917/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (455/128) (14557/1048576) (by norm_num) hx8
  have hc8r : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9102214141/10000000000) := cos_encl2 _ (455/128) (isub (-230363981/250000000) (-9102214141/10000000000) (imul_py (-9158827981/10000000000) (-45789727/50000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-55731259/10000000000) (55731259/10000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886922091/10000000000) := sin_encl2 _ (455/128) (iadd (-4141606311/10000000000) (-3886922091/10000000000) (imul_py (-2007228813/5000000000) (-501758847/1250000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-25429737/2000000000) (25429737/2000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9102214141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886922091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-162891999/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-791564781/2500000000) := imul_px (-162891999/500000000) (-791564781/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-732139773/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1352088881/10000000000) := imul_px (-732139773/5000000000) (-1352088881/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1756454709/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-592072107/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (280099999/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1736376889/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62108947127588116637/2048000000000000000) := imul_nn (193905068949838813/6400000000000000) (62108947127588116637/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2707685/524288) (2723099/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10607/2048) (7707/524288) (by norm_num) hx9
  have hc9r : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (578959077/1250000000) := cos_encl2 _ (10607/2048) (isub (4368643061/10000000000) (578959077/1250000000) (imul_nn (4499914717/10000000000) (14063753/31250000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-16408957/1250000000) (16408957/1250000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215740761/2500000000) := sin_encl2 _ (10607/2048) (iadd (-89962391/100000000) (-2215740761/2500000000) (imul_py (-4465041747/5000000000) (-178582373/200000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-33077803/5000000000) (33077803/5000000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (578959077/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2215740761/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1431429951/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1543891609/10000000000) := imul_nn (1431429951/10000000000) (1543891609/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2998747797/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2904039213/10000000000) := imul_px (-2998747797/10000000000) (-2904039213/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-162512379/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (71949479/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-197747807/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (113742913/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32543586411843956223/1024000000000000000) := imul_nn (81281253782656783/2560000000000000) (32543586411843956223/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350531/1048576) (382653/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (179/512) (16061/1048576) (by norm_num) hx10
  have hc10r : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472376559/500000000) := cos_encl2 _ (179/512) (isub (9341498447/10000000000) (472376559/500000000) (imul_nn (939396377/1000000000) (9395065857/10000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-52465323/10000000000) (52465323/10000000000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3569212267/10000000000) := sin_encl2 _ (179/512) (iadd (656200541/2000000000) (3569212267/10000000000) (imul_nn (3424906583/10000000000) (3425308389/10000000000) pt117.2 hd10.1 (by norm_num)) (imul_px (-71951939/5000000000) (71951939/5000000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (472376559/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3569212267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (14506873/50000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (746893267/2500000000) := imul_nn (14506873/50000000) (746893267/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (1019046137/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (564342273/5000000000) := imul_nn (1019046137/10000000000) (564342273/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1288174921/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3347320463/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (82129833/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1697399111/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (423228515648747101/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67781305676216767221/2048000000000000000) := imul_nn (423228515648747101/12800000000000000) (67781305676216767221/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1728767/1048576) (1762049/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3409/2048) (16641/1048576) (by norm_num) hx11
  have hc11r : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-194512449/2500000000) := cos_encl2 _ (3409/2048) (isub (-547087817/5000000000) (-194512449/2500000000) (imul_py (-468085831/5000000000) (-117006721/1250000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-39500993/2500000000) (39500993/2500000000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2492734957/2500000000) := sin_encl2 _ (3409/2048) (iadd (621248237/625000000) (2492734957/2500000000) (imul_nn (398193157/400000000) (1991216539/2000000000) pt120.2 hd11.1 (by norm_num)) (imul_nx (-14857133/10000000000) (14857133/10000000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-194512449/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2492734957/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-329906501/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-230236889/10000000000) := imul_px (-329906501/10000000000) (-230236889/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2941390383/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (300635269/1000000000) := imul_nn (2941390383/10000000000) (300635269/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (2246443341/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1558541787/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3762688713/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4703751801/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp124 rp125 h1 h2
  have hx12r : (877172047374833239/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70240856269582638431/2048000000000000000) := imul_nn (877172047374833239/25600000000000000) (70240856269582638431/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2986469/1048576) (3021339/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5867/2048) (17435/1048576) (by norm_num) hx12
  have hc12r : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299138913/312500000) := cos_encl2 _ (5867/2048) (isub (-9664667671/10000000000) (-299138913/312500000) (imul_py (-1923844259/2000000000) (-1202236449/1250000000) pt123.1 hd12.1 (by norm_num)) (imul_px (-5680797/1250000000) (5680797/1250000000) pt123.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893178279/10000000000) := sin_encl2 _ (5867/2048) (iadd (257291687/1000000000) (2893178279/10000000000) (imul_nn (2732858661/10000000000) (341654561/1250000000) pt123.2 hd12.1 (by norm_num)) (imul_nx (-159941791/10000000000) (159941791/10000000000) pt123.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-299138913/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2893178279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2789950919/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-10840789/40000000) := imul_px (-2789950919/10000000000) (-10840789/40000000) hp12 hc12 (by norm_num)
  have hi12 : (728456739/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (208797283/2500000000) := imul_nn (728456739/10000000000) (208797283/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-271753789/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (101721581/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1122786363/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5538940933/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (905427123183591447/25600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7250342348739050881/204800000000000000) := imul_nn (905427123183591447/25600000000000000) (7250342348739050881/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (259019/65536) (261237/65536) hx13r (by norm_num)
  have hd13 := dtrig _ (8129/2048) (1109/65536) (by norm_num) hx13
  have hc13r : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-265621611/400000000) := cos_encl2 _ (8129/2048) (isub (-3445358019/5000000000) (-265621611/400000000) (imul_py (-6766112533/10000000000) (-338257189/500000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-24920701/2000000000) (24920701/2000000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7247853777/10000000000) := sin_encl2 _ (8129/2048) (iadd (-7477900323/10000000000) (-7247853777/10000000000) (imul_py (-3681702093/5000000000) (-3681174957/5000000000) pt126.2 hd13.1 (by norm_num)) (imul_nx (-114496137/10000000000) (114496137/10000000000) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-265621611/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7247853777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-382228359/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-902607289/5000000000) := imul_px (-382228359/2000000000) (-902607289/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2073997501/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1970311263/10000000000) := imul_px (-2073997501/10000000000) (-1970311263/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2454649373/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-699164127/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2417147951/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (356862967/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp130 rp131 h1 h2
  have hx14r : (11644840466923187/320000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9324779192032471073/256000000000000000) := imul_nn (11644840466923187/320000000000000) (9324779192032471073/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5215823/1048576) (5252529/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10223/2048) (18353/1048576) (by norm_num) hx14
  have hc14r : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2925171627/10000000000) := cos_encl2 _ (10223/2048) (isub (2588259759/10000000000) (2925171627/10000000000) (imul_nn (689126137/2500000000) (1378463419/5000000000) pt129.1 hd14.1 (by norm_num)) (imul_nx (-168244789/10000000000) (168244789/10000000000) pt129.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9562732017/10000000000) := sin_encl2 _ (10223/2048) (iadd (-9660712189/10000000000) (-9562732017/10000000000) (imul_py (-2403114573/2500000000) (-4805492957/5000000000) pt129.2 hd14.1 (by norm_num)) (imul_px (-48253897/10000000000) (48253897/10000000000) pt129.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2925171627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9562732017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (84703131/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (48861589/625000000) := imul_nn (84703131/1250000000) (48861589/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-2581935329/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-20028737/80000000) := imul_px (-2581935329/10000000000) (-20028737/80000000) hp14 hs14 (by norm_num)
  have hS14 : (-71080973/400000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-61654283/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-82393689/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (213007509/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp133 rp134 h1 h2
  have hx15r : (955941720988748663/25600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299017402478833753/8000000000000000) := imul_nn (955941720988748663/25600000000000000) (299017402478833753/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3106649/524288) (3125415/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (3043/512) (9383/524288) (by norm_num) hx15
  have hc15r : (9366963481/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9487780663/10000000000) := cos_encl2 _ (3043/512) (isub (9366963481/10000000000) (9487780663/10000000000) (imul_nn (9426617137/10000000000) (9428127007/10000000000) pt132.1 hd15.1 (by norm_num)) (imul_nx (-7456707/1250000000) (7456707/1250000000) pt132.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-14007847/40000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1581982063/5000000000) := sin_encl2 _ (3043/512) (iadd (-14007847/40000000) (-1581982063/5000000000) (imul_py (-3333229839/10000000000) (-3332696037/10000000000) pt132.2 hd15.1 (by norm_num)) (imul_px (-168731911/10000000000) (168731911/10000000000) pt132.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9366963481/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9487780663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-14007847/40000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1581982063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2367907397/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2449735823/10000000000) := imul_nn (2367907397/10000000000) (2449735823/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-904203149/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-24994673/312500000) := imul_px (-904203149/10000000000) (-24994673/312500000) hp15 hs15 (by norm_num)
  have hS15 : (2308137/39062500) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1833192993/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1068990527/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (265208009/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp136 rp137 h1 h2
  have hx16r : (489361909475155613/12800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19593191352894297123/512000000000000000) := imul_nn (489361909475155613/12800000000000000) (19593191352894297123/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (558139/1048576) (596933/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (141/256) (19397/1048576) (by norm_num) hx16
  have hc16r : (842288913/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4308985593/5000000000) := cos_encl2 _ (141/256) (isub (842288913/1000000000) (4308985593/5000000000) (imul_nn (851970119/1000000000) (4260579563/5000000000) pt135.1 hd16.1 (by norm_num)) (imul_px (-4840603/500000000) (4840603/500000000) pt135.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2537503809/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5391159029/10000000000) := sin_encl2 _ (141/256) (iadd (2537503809/5000000000) (5391159029/10000000000) (imul_nn (1046527121/2000000000) (2616765521/5000000000) pt135.2 hd16.1 (by norm_num)) (imul_px (-157627987/10000000000) (157627987/10000000000) pt135.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (842288913/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4308985593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2537503809/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5391159029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (2060599633/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (16831983/78125000) := imul_nn (2060599633/10000000000) (16831983/78125000) hp16 hc16 (by norm_num)
  have hi16 : (620782173/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (842369/6250000) := imul_nn (620782173/5000000000) (842369/6250000) hp16 hs16 (by norm_num)
  have hS16 : (530296541/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3987686817/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (172573819/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1612998409/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp139 rp140 h1 h2
  have hx17r : (250031077612878107/6400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80086441596462356637/2048000000000000000) := imul_nn (250031077612878107/6400000000000000) (80086441596462356637/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1434277/1048576) (1473883/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (355/256) (19803/1048576) (by norm_num) hx17
  have hc17r : (1644405803/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2016063219/10000000000) := cos_encl2 _ (355/256) (isub (1644405803/10000000000) (2016063219/10000000000) (imul_nn (18300713/100000000) (915198861/5000000000) pt138.1 hd17.1 (by norm_num)) (imul_px (-185665497/10000000000) (185665497/10000000000) pt138.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4897366851/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9865623273/10000000000) := sin_encl2 _ (355/256) (iadd (4897366851/5000000000) (9865623273/10000000000) (imul_nn (1965860377/2000000000) (983105509/1000000000) pt138.2 hd17.1 (by norm_num)) (imul_px (-34568183/10000000000) (34568183/10000000000) pt138.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1644405803/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (2016063219/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4897366851/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9865623273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (97523981/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (244483723/5000000000) := imul_nn (97523981/2500000000) (244483723/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (580891543/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2392766537/10000000000) := imul_nn (580891543/2500000000) (2392766537/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (3041578629/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4476654263/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2496139991/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2002882473/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-559581783/2500000000) (-1497026981/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (4302428793/1250000000) (55288553579/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (1657907677/2500000000) (4156223291/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (242579587/62500000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (3105198659/500000000) := iadd (242579587/62500000) (3105198659/500000000) (iadd (8045275803/2500000000) (26895763299/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (41940517813/10000000000) (12357576763/2000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-2002882473/10000000000) (-1228568901/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (9875156231/2500000000) (40677031129/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (498411117/2000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (6072535341/2500000000) := isub (498411117/2000000000) (6072535341/2500000000) (isub (21584543357/5000000000) (3986922893/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-244483723/10000000000) (-192000337/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (250310931/78125000) (33025552589/10000000000) hT hi17 (by norm_num)
  have hY := iadd (6359063089/2000000000) (8208388063/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (5379057077/10000000000) (3374424511/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-1196383269/10000000000) (-45745209/400000000) hM hi17 (by norm_num)
  have hYI := isub (3261343651/5000000000) (7945232291/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-76302361393/400000000) (-1903843383789/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2156600953/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-11659178367/1250000000) (-14853630879/2000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (0) (25801213/500000000) hwi hi17 (by norm_num)
  have hZ := iadd (-11659178367/1250000000) (-14750426027/2000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (105450767/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-456434342589/10000000000) (-88474121667/2000000000) hw hi17 (by norm_num)
  have hZI := isub (88474121667/2000000000) (114134948339/2500000000) g3 g4 (by norm_num)
  have hPR2 : (2742341889/1250000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (45844785409/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (687922813/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (23266737877/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2742341889/1250000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (687922813/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (1/2) (65/128) (28267/2048) (4069075/16777216) (2742341889/1250000000) (687922813/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (28267/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (28267/2048) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp141 rp142 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9796595676456547339/1024000000000000000) := imul_nn (122340477368665971/12800000000000000) (9796595676456547339/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433733/1048576) (3443451/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1679/512) (4859/1048576) (by norm_num) hx2
  have hc2r : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4949435091/5000000000) := cos_encl2 _ (1679/512) (isub (-12389623/12500000) (-4949435091/5000000000) (imul_py (-4952668733/5000000000) (-2476307779/2500000000) pt69.1 hd2.1 (by norm_num)) (imul_nx (-3180467/5000000000) (3180467/5000000000) pt69.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-663389603/5000000000) := sin_encl2 _ (1679/512) (iadd (-1418594701/10000000000) (-663389603/5000000000) (imul_py (-1372694323/10000000000) (-42896237/312500000) pt69.2 hd2.1 (by norm_num)) (imul_nx (-22950189/5000000000) (22950189/5000000000) pt69.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4949435091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-663389603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-871347489/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6924157859/10000000000) := imul_px (-871347489/1250000000) (-6924157859/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-498840413/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-185613681/2000000000) := imul_px (-498840413/5000000000) (-185613681/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (378652511/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3075842141/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-498840413/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-185613681/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp143 rp144 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31054473563806594733/2048000000000000000) := imul_nn (193905068949756917/12800000000000000) (31054473563806594733/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2723389/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (663/256) (7741/1048576) (by norm_num) hx3
  have hc3r : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059645249/1250000000) := cos_encl2 _ (663/256) (isub (-534674233/625000000) (-1059645249/1250000000) (imul_py (-2129022723/2500000000) (-2128964707/2500000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-9674209/2500000000) (9674209/2500000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (21218573/40000000) := sin_encl2 _ (663/256) (iadd (5178762153/10000000000) (21218573/40000000) (imul_nn (2620815641/5000000000) (5241774121/10000000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-62869129/10000000000) (62869129/10000000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1059645249/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (21218573/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2448449993/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4810993017/10000000000) := imul_px (-2448449993/5000000000) (-4810993017/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1469535947/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (759116073/2500000000) := imul_nn (1469535947/5000000000) (759116073/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-933839949/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-433787719/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (485347767/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2108395887/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp145 rp146 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1959319135290054413/102400000000000000) := imul_nn (244680954737496087/12800000000000000) (1959319135290054413/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (279069/1048576) (298467/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (141/512) (9699/1048576) (by norm_num) hx4
  have hc4r : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9648342527/10000000000) := cos_encl2 _ (141/512) (isub (9597626831/10000000000) (9648342527/10000000000) (imul_nn (4811389423/5000000000) (601449407/625000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-5030403/2000000000) (5030403/2000000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808240139/10000000000) := sin_encl2 _ (141/512) (iadd (2630100807/10000000000) (2808240139/10000000000) (imul_nn (271911231/1000000000) (679807159/2500000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-89011503/10000000000) (89011503/10000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9648342527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2808240139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (93919667/200000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2386103533/5000000000) := imul_nn (93919667/200000000) (2386103533/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (321717801/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (277799081/2000000000) := imul_nn (321717801/2500000000) (277799081/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (707075863/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (303705619/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (25220799/78125000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (874347823/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp147 rp148 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4549398147079986233/204800000000000000) := imul_nn (568131583088907951/25600000000000000) (4549398147079986233/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3505101/1048576) (3527731/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1717/512) (11315/1048576) (by norm_num) hx5
  have hc5r : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-975301581/1000000000) := cos_encl2 _ (1717/512) (isub (-979897989/1000000000) (-975301581/1000000000) (imul_py (-9776282443/10000000000) (-9775713257/10000000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-22697447/10000000000) (22697447/10000000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499446443/2500000000) := sin_encl2 _ (1717/512) (iadd (-110444827/500000000) (-499446443/2500000000) (imul_py (-525850597/2500000000) (-525819981/2500000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-13186769/1250000000) (13186769/1250000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-975301581/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-499446443/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2163741331/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2126681169/5000000000) := imul_px (-2163741331/5000000000) (-2126681169/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-60969111/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-3403317/39062500) := imul_px (-60969111/625000000) (-3403317/39062500) hp5 hs5 (by norm_num)
  have hS5 : (-149917921/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-304076537/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (140797281/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (131307107/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp149 rp150 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10129532983338917663/409600000000000000) := imul_nn (632491092637173713/25600000000000000) (10129532983338917663/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6166839/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3005/512) (12599/1048576) (by norm_num) hx6
  have hc6r : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9203350363/10000000000) := cos_encl2 _ (3005/512) (isub (284562823/312500000) (9203350363/10000000000) (imul_nn (366173997/400000000) (4577505387/5000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-48339589/10000000000) (48339589/10000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-782572839/2000000000) := sin_encl2 _ (3005/512) (iadd (-4133155789/10000000000) (-782572839/2000000000) (imul_py (-4023155197/10000000000) (-4022864787/10000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-6875037/625000000) (6875037/625000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9203350363/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-782572839/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3614878903/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1852512603/5000000000) := imul_nn (3614878903/10000000000) (1852512603/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-16638991/100000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1553318051/10000000000) := imul_px (-16638991/100000000) (-1553318051/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2115699693/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1244359529/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (147214349/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1072824089/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp151 rp152 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13751260545842929617/512000000000000000) := imul_nn (686906282616195787/25600000000000000) (13751260545842929617/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1782089/1048576) (1809079/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3507/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-160475667/1250000000) := cos_encl2 _ (3507/2048) (isub (-307748507/2000000000) (-160475667/1250000000) (imul_py (-1411332377/10000000000) (-705607747/5000000000) pt108.1 hd7.1 (by norm_num)) (imul_px (-63705079/5000000000) (63705079/5000000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4959034861/5000000000) := sin_encl2 _ (3507/2048) (iadd (9880922617/10000000000) (4959034861/5000000000) (imul_nn (1237385779/1250000000) (9899906107/10000000000) pt108.2 hd7.1 (by norm_num)) (imul_nx (-3632723/2000000000) (3632723/2000000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-160475667/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4959034861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-572815559/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-235350619/5000000000) := imul_px (-572815559/10000000000) (-235350619/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1811397097/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (57689401/156250000) := imul_nn (1811397097/5000000000) (57689401/156250000) hp7 hs7 (by norm_num)
  have hS7 : (771442067/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (100900891/500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (421165159/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4764945753/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp153 rp154 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58779574058689110109/2048000000000000000) := imul_nn (734042864212652053/25600000000000000) (58779574058689110109/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3741917/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (455/128) (14557/1048576) (by norm_num) hx8
  have hc8r : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9102214141/10000000000) := cos_encl2 _ (455/128) (isub (-230363981/250000000) (-9102214141/10000000000) (imul_py (-9158827981/10000000000) (-45789727/50000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-55731259/10000000000) (55731259/10000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886922091/10000000000) := sin_encl2 _ (455/128) (iadd (-4141606311/10000000000) (-3886922091/10000000000) (imul_py (-2007228813/5000000000) (-501758847/1250000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-25429737/2000000000) (25429737/2000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9102214141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886922091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-160267089/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1557618517/5000000000) := imul_px (-160267089/500000000) (-1557618517/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1440683531/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-665150449/5000000000) := imul_px (-1440683531/10000000000) (-665150449/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-831228823/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-548609607/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2770968059/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (686928971/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp155 rp156 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62108947127588116637/2048000000000000000) := imul_nn (193905068949838813/6400000000000000) (62108947127588116637/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2707685/524288) (2723099/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10607/2048) (7707/524288) (by norm_num) hx9
  have hc9r : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (578959077/1250000000) := cos_encl2 _ (10607/2048) (isub (4368643061/10000000000) (578959077/1250000000) (imul_nn (4499914717/10000000000) (14063753/31250000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-16408957/1250000000) (16408957/1250000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215740761/2500000000) := sin_encl2 _ (10607/2048) (iadd (-89962391/100000000) (-2215740761/2500000000) (imul_py (-4465041747/5000000000) (-178582373/200000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-33077803/5000000000) (33077803/5000000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (578959077/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2215740761/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (140706799/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (758807809/5000000000) := imul_nn (140706799/1000000000) (758807809/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2947711139/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-178413403/625000000) := imul_px (-2947711139/10000000000) (-178413403/625000000) hp9 hs9 (by norm_num)
  have hS9 : (-31923707/1250000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (105099101/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-4418577/250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (580030407/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp157 rp158 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32543586411843956223/1024000000000000000) := imul_nn (81281253782656783/2560000000000000) (32543586411843956223/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350531/1048576) (382653/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (179/512) (16061/1048576) (by norm_num) hx10
  have hc10r : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472376559/500000000) := cos_encl2 _ (179/512) (isub (9341498447/10000000000) (472376559/500000000) (imul_nn (939396377/1000000000) (9395065857/10000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-52465323/10000000000) (52465323/10000000000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3569212267/10000000000) := sin_encl2 _ (179/512) (iadd (656200541/2000000000) (3569212267/10000000000) (imul_nn (3424906583/10000000000) (3425308389/10000000000) pt117.2 hd10.1 (by norm_num)) (imul_px (-71951939/5000000000) (71951939/5000000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (472376559/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3569212267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (356206093/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (733577527/2500000000) := imul_nn (356206093/1250000000) (733577527/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (100087853/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1108562167/10000000000) := imul_nn (100087853/1000000000) (1108562167/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (162141193/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (209669157/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (16482709/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (844296287/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp159 rp160 h1 h2
  have hx11r : (423228515648747101/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67781305676216767221/2048000000000000000) := imul_nn (423228515648747101/12800000000000000) (67781305676216767221/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1728767/1048576) (1762049/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3409/2048) (16641/1048576) (by norm_num) hx11
  have hc11r : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-194512449/2500000000) := cos_encl2 _ (3409/2048) (isub (-547087817/5000000000) (-194512449/2500000000) (imul_py (-468085831/5000000000) (-117006721/1250000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-39500993/2500000000) (39500993/2500000000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2492734957/2500000000) := sin_encl2 _ (3409/2048) (iadd (621248237/625000000) (2492734957/2500000000) (imul_nn (398193157/400000000) (1991216539/2000000000) pt120.2 hd11.1 (by norm_num)) (imul_nx (-14857133/10000000000) (14857133/10000000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-194512449/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2492734957/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-323783709/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-56490977/2500000000) := imul_px (-323783709/10000000000) (-56490977/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2886800929/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2950557273/10000000000) := imul_nn (2886800929/10000000000) (2950557273/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2270475379/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (782185651/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3710936379/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4639149847/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp161 rp162 h1 h2
  have hx12r : (877172047374833239/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70240856269582638431/2048000000000000000) := imul_nn (877172047374833239/25600000000000000) (70240856269582638431/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2986469/1048576) (3021339/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5867/2048) (17435/1048576) (by norm_num) hx12
  have hc12r : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299138913/312500000) := cos_encl2 _ (5867/2048) (isub (-9664667671/10000000000) (-299138913/312500000) (imul_py (-1923844259/2000000000) (-1202236449/1250000000) pt123.1 hd12.1 (by norm_num)) (imul_px (-5680797/1250000000) (5680797/1250000000) pt123.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893178279/10000000000) := sin_encl2 _ (5867/2048) (iadd (257291687/1000000000) (2893178279/10000000000) (imul_nn (2732858661/10000000000) (341654561/1250000000) pt123.2 hd12.1 (by norm_num)) (imul_nx (-159941791/10000000000) (159941791/10000000000) pt123.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-299138913/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2893178279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1368155301/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1329045329/5000000000) := imul_px (-1368155301/5000000000) (-1329045329/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (357225669/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (81913157/1000000000) := imul_nn (357225669/5000000000) (81913157/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-465835223/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (235325973/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4425387717/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5458281417/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp163 rp164 h1 h2
  have hx13r : (905427123183591447/25600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7250342348739050881/204800000000000000) := imul_nn (905427123183591447/25600000000000000) (7250342348739050881/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (259019/65536) (261237/65536) hx13r (by norm_num)
  have hd13 := dtrig _ (8129/2048) (1109/65536) (by norm_num) hx13
  have hc13r : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-265621611/400000000) := cos_encl2 _ (8129/2048) (isub (-3445358019/5000000000) (-265621611/400000000) (imul_py (-6766112533/10000000000) (-338257189/500000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-24920701/2000000000) (24920701/2000000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7247853777/10000000000) := sin_encl2 _ (8129/2048) (iadd (-7477900323/10000000000) (-7247853777/10000000000) (imul_py (-3681702093/5000000000) (-3681174957/5000000000) pt126.2 hd13.1 (by norm_num)) (imul_nx (-114496137/10000000000) (114496137/10000000000) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-265621611/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7247853777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-18732263/100000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1769400373/10000000000) := imul_px (-18732263/100000000) (-1769400373/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1016425541/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-386244331/2000000000) := imul_px (-1016425541/5000000000) (-386244331/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2339061523/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1298748427/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (478507327/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1763529881/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp165 rp166 h1 h2
  have hx14r : (11644840466923187/320000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9324779192032471073/256000000000000000) := imul_nn (11644840466923187/320000000000000) (9324779192032471073/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5215823/1048576) (5252529/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10223/2048) (18353/1048576) (by norm_num) hx14
  have hc14r : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2925171627/10000000000) := cos_encl2 _ (10223/2048) (isub (2588259759/10000000000) (2925171627/10000000000) (imul_nn (689126137/2500000000) (1378463419/5000000000) pt129.1 hd14.1 (by norm_num)) (imul_nx (-168244789/10000000000) (168244789/10000000000) pt129.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9562732017/10000000000) := sin_encl2 _ (10223/2048) (iadd (-9660712189/10000000000) (-9562732017/10000000000) (imul_py (-2403114573/2500000000) (-4805492957/5000000000) pt129.2 hd14.1 (by norm_num)) (imul_px (-48253897/10000000000) (48253897/10000000000) pt129.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2925171627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9562732017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (663797159/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1225331/16000000) := imul_nn (663797159/10000000000) (1225331/16000000) hp14 hc14 (by norm_num)
  have hi14 : (-63231173/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2452502817/10000000000) := imul_px (-63231173/250000000) (-2452502817/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-418816091/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-66614569/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-27342057/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (214911389/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp167 rp168 h1 h2
  have hx15r : (955941720988748663/25600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299017402478833753/8000000000000000) := imul_nn (955941720988748663/25600000000000000) (299017402478833753/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3106649/524288) (3125415/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (3043/512) (9383/524288) (by norm_num) hx15
  have hc15r : (9366963481/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9487780663/10000000000) := cos_encl2 _ (3043/512) (isub (9366963481/10000000000) (9487780663/10000000000) (imul_nn (9426617137/10000000000) (9428127007/10000000000) pt132.1 hd15.1 (by norm_num)) (imul_nx (-7456707/1250000000) (7456707/1250000000) pt132.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-14007847/40000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1581982063/5000000000) := sin_encl2 _ (3043/512) (iadd (-14007847/40000000) (-1581982063/5000000000) (imul_py (-3333229839/10000000000) (-3332696037/10000000000) pt132.2 hd15.1 (by norm_num)) (imul_px (-168731911/10000000000) (168731911/10000000000) pt132.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9366963481/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9487780663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-14007847/40000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1581982063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2318336883/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2398452023/10000000000) := imul_nn (2318336883/10000000000) (2398452023/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-44263709/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-391542827/5000000000) := imul_px (-44263709/500000000) (-391542827/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (643072519/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1865535471/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-204396893/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (291471291/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp169 rp170 h1 h2
  have hx16r : (489361909475155613/12800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19593191352894297123/512000000000000000) := imul_nn (489361909475155613/12800000000000000) (19593191352894297123/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (558139/1048576) (596933/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (141/256) (19397/1048576) (by norm_num) hx16
  have hc16r : (842288913/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4308985593/5000000000) := cos_encl2 _ (141/256) (isub (842288913/1000000000) (4308985593/5000000000) (imul_nn (851970119/1000000000) (4260579563/5000000000) pt135.1 hd16.1 (by norm_num)) (imul_px (-4840603/500000000) (4840603/500000000) pt135.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2537503809/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5391159029/10000000000) := sin_encl2 _ (141/256) (iadd (2537503809/5000000000) (5391159029/10000000000) (imul_nn (1046527121/2000000000) (2616765521/5000000000) pt135.2 hd16.1 (by norm_num)) (imul_px (-157627987/10000000000) (157627987/10000000000) pt135.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (842288913/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4308985593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2537503809/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5391159029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (80657817/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2108327633/10000000000) := imul_nn (80657817/400000000) (2108327633/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1214960299/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1318910137/10000000000) := imul_nn (1214960299/10000000000) (1318910137/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (332439743/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (62091611/156250000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (96487917/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (402595357/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp171 rp172 h1 h2
  have hx17r : (250031077612878107/6400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80086441596462356637/2048000000000000000) := imul_nn (250031077612878107/6400000000000000) (80086441596462356637/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1434277/1048576) (1473883/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (355/256) (19803/1048576) (by norm_num) hx17
  have hc17r : (1644405803/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2016063219/10000000000) := cos_encl2 _ (355/256) (isub (1644405803/10000000000) (2016063219/10000000000) (imul_nn (18300713/100000000) (915198861/5000000000) pt138.1 hd17.1 (by norm_num)) (imul_px (-185665497/10000000000) (185665497/10000000000) pt138.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4897366851/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9865623273/10000000000) := sin_encl2 _ (355/256) (iadd (4897366851/5000000000) (9865623273/10000000000) (imul_nn (1965860377/2000000000) (983105509/1000000000) pt138.2 hd17.1 (by norm_num)) (imul_px (-34568183/10000000000) (34568183/10000000000) pt138.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1644405803/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (2016063219/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4897366851/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9865623273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (381556141/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (239131677/5000000000) := imul_nn (381556141/10000000000) (239131677/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2272699833/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (146274123/625000000) := imul_nn (2272699833/10000000000) (146274123/625000000) hp17 hs17 (by norm_num)
  have hS17 : (608214817/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2226063229/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2465675667/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (987691849/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-68477531/312500000) (-1473020259/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (8499838969/2500000000) (54529463859/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (6486454397/10000000000) (4065238509/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (38294529281/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (30593460309/5000000000) := iadd (38294529281/10000000000) (30593460309/5000000000) (iadd (7952018721/2500000000) (132641109/25000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (67093697/16000000) (30724672507/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-243064791/1250000000) (-1194311651/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (38635897161/10000000000) (2486660091/625000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (167065541/500000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (24757966181/10000000000) := isub (167065541/500000000) (24757966181/10000000000) (isub (10781968069/2500000000) (31696931671/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-47079049/2000000000) (-36963251/2000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (783460001/250000000) (6460516617/2000000000) hT hi17 (by norm_num)
  have hY := iadd (6220600959/2000000000) (3211776683/1000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (210452059/400000000) (660110851/1000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-1151908719/10000000000) (-1100838981/10000000000) hM hi17 (by norm_num)
  have hYI := isub (795267557/1250000000) (7753017229/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-953778907061/5000000000) (-380768432617/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (430908203/2000000000) (862640381/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-45615749907/5000000000) (-72642266881/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (39173/800000) (504727861/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-45370918657/5000000000) (-71632811159/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (16441567/2000000000) (206284641/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-111610538533/2500000000) (-43268617661/1000000000) hw hi17 (by norm_num)
  have hZI := isub (86553676889/2000000000) (446648438773/10000000000) g3 g4 (by norm_num)
  have hPR2 : (21790832937/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (4528427699/1000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (793107927/5000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (4753269817/2000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21790832937/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (793107927/5000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (65/128) (33/64) (28267/2048) (1989999/8388608) (21790832937/10000000000) (793107927/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (28267/2048) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28267/2048) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (9796595676430824369/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (9796595676430824369/1024000000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3443315/1048576) (3453325/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6735/2048) (5005/1048576) (by norm_num) hx2
  have hc2r : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885073331/10000000000) := cos_encl2 _ (6735/2048) (isub (-395966673/400000000) (-9885073331/10000000000) (imul_py (-4946088211/5000000000) (-4946031867/5000000000) pt173.1 hd2.1 (by norm_num)) (imul_nx (-6990403/10000000000) (6990403/10000000000) pt173.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354323931/2500000000) := sin_encl2 _ (6735/2048) (iadd (-302349179/2000000000) (-354323931/2500000000) (imul_py (-5720817/39062500) (-1464512467/10000000000) pt173.2 hd2.1 (by norm_num)) (imul_nx (-47216743/10000000000) (47216743/10000000000) pt173.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885073331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-354323931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6999769641/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-695205187/1000000000) := imul_px (-6999769641/10000000000) (-695205187/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-534483013/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-7787241/78125000) := imul_px (-534483013/5000000000) (-7787241/78125000) hp2 hs2 (by norm_num)
  have hS2 : (3000230359/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (304794813/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-534483013/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-7787241/78125000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (15527236781877560263/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (15527236781877560263/1024000000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1361353/524288) (1369143/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5333/2048) (3895/524288) (by norm_num) hx3
  have hc3r : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8551179911/10000000000) := cos_encl2 _ (5333/2048) (isub (-345100041/400000000) (-8551179911/10000000000) (imul_py (-4294729493/5000000000) (-171784439/200000000) pt174.1 hd3.1 (by norm_num)) (imul_px (-38042039/10000000000) (38042039/10000000000) pt174.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2592237807/5000000000) := sin_encl2 _ (5333/2048) (iadd (5056710009/10000000000) (2592237807/5000000000) (imul_nn (1280130539/2500000000) (5120663467/10000000000) pt174.2 hd3.1 (by norm_num)) (imul_nx (-63812147/10000000000) (63812147/10000000000) pt174.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8551179911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2592237807/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4981091493/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-611854033/1250000000) := imul_px (-4981091493/10000000000) (-611854033/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (1447270877/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (598651853/2000000000) := imul_nn (1447270877/5000000000) (598651853/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-990430567/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-923442067/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (114098483/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1996492417/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (19593191352874792893/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (19593191352874792893/1024000000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (298019/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (601/2048) (9693/1048576) (by norm_num) hx4
  have hc4r : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799617723/5000000000) := cos_encl2 _ (601/2048) (isub (9545347677/10000000000) (4799617723/5000000000) (imul_nn (4786043533/5000000000) (9572496057/10000000000) pt175.1 hd4.1 (by norm_num)) (imul_px (-26739389/10000000000) (26739389/10000000000) pt175.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981119709/10000000000) := sin_encl2 _ (601/2048) (iadd (2804020479/10000000000) (2981119709/10000000000) (imul_nn (2892508299/10000000000) (2892631889/10000000000) pt175.2 hd4.1 (by norm_num)) (imul_px (-4424391/500000000) (4424391/500000000) pt175.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4799617723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981119709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2360630753/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1199904717/2500000000) := imul_nn (2360630753/5000000000) (1199904717/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (277381493/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (149056021/1000000000) := imul_nn (277381493/2000000000) (149056021/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (685100093/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1476367367/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3212483193/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3487052627/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (45493981470748331589/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (45493981470748331589/2048000000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (881931/262144) (887541/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (27/8) (2805/262144) (by norm_num) hx5
  have hc5r : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703533547/10000000000) := cos_encl2 _ (27/8) (isub (-9753588421/10000000000) (-9703533547/10000000000) (imul_py (-486441973/500000000) (-2432070627/2500000000) pt176.1 hd5.1 (by norm_num)) (imul_nx (-24748961/10000000000) (24748961/10000000000) pt176.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104352467/5000000000) := sin_encl2 _ (27/8) (iadd (-483407781/2000000000) (-1104352467/5000000000) (imul_py (-3700701/16000000) (-1156402857/5000000000) pt176.2 hd5.1 (by norm_num)) (imul_nx (-5205039/500000000) (5205039/500000000) pt176.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703533547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1104352467/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4361939039/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2142664099/5000000000) := imul_px (-4361939039/10000000000) (-2142664099/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1080933079/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-975420499/10000000000) := imul_px (-1080933079/10000000000) (-975420499/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1621538667/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-166574183/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1065775057/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (9811063/39062500) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6r : (50647664916643029307/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (50647664916643029307/2048000000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3083205/524288) (3095611/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3017/512) (6203/524288) (by norm_num) hx6
  have hc6r : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9291828063/10000000000) := cos_encl2 _ (3017/512) (isub (9201085673/10000000000) (9291828063/10000000000) (imul_nn (4623066639/5000000000) (4623390229/5000000000) pt177.1 hd6.1 (by norm_num)) (imul_nx (-9009521/2000000000) (9009521/2000000000) pt177.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739566313/2000000000) := sin_encl2 _ (3017/512) (iadd (-489612577/1250000000) (-739566313/2000000000) (imul_py (-1903749667/5000000000) (-3807232847/10000000000) pt177.2 hd6.1 (by norm_num)) (imul_px (-54700641/5000000000) (54700641/5000000000) pt177.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9291828063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-739566313/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3704110759/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (474171771/1250000000) := imul_nn (3704110759/10000000000) (474171771/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-799534253/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1488647989/10000000000) := imul_px (-799534253/5000000000) (-1488647989/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (520643023/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (76899397/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (66560201/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1022984139/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (55005042183320131193/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (55005042183320131193/2048000000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1808517/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3559/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-766661213/5000000000) := cos_encl2 _ (3559/2048) (isub (-895483209/5000000000) (-766661213/5000000000) (imul_py (-831107633/5000000000) (-831036789/5000000000) pt178.1 hd7.1 (by norm_num)) (imul_px (-8046947/625000000) (8046947/625000000) pt178.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9882587501/10000000000) := sin_encl2 _ (3559/2048) (iadd (9838340687/10000000000) (9882587501/10000000000) (imul_nn (394401753/400000000) (9860884363/10000000000) pt178.2 hd7.1 (by norm_num)) (imul_nx (-10851569/5000000000) (10851569/5000000000) pt178.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-766661213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9882587501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-135384387/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-2853987/50000000) := imul_px (-135384387/2000000000) (-2853987/50000000) hp7 hc7 (by norm_num)
  have hi7 : (3662438631/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3735268389/10000000000) := imul_nn (3662438631/10000000000) (3735268389/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1405650157/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (236247913/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4194920239/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (297390783/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (58779574058637494567/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (58779574058637494567/2048000000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3741549/1048576) (3770515/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (917/256) (14483/1048576) (by norm_num) hx8
  have hc8r : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2246474733/2500000000) := cos_encl2 _ (917/256) (isub (-9104533447/10000000000) (-2246474733/2500000000) (imul_py (-9045647607/10000000000) (-2261196193/2500000000) pt179.1 hd8.1 (by norm_num)) (imul_nx (-736073/125000000) (736073/125000000) pt179.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4138016707/10000000000) := sin_encl2 _ (917/256) (iadd (-1097075381/2500000000) (-4138016707/10000000000) (imul_py (-85267249/200000000) (-4262955781/10000000000) pt179.2 hd8.1 (by norm_num)) (imul_nx (-62469537/5000000000) (62469537/5000000000) pt179.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2246474733/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4138016707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-804734993/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3125798189/10000000000) := imul_px (-804734993/2500000000) (-3125798189/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1551499511/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1439433631/10000000000) := imul_px (-1551499511/10000000000) (-1439433631/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-362657963/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-247162977/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (330427591/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3318818897/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (15527236781884118207/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (15527236781884118207/512000000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1361547/262144) (1369205/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10667/2048) (3829/262144) (by norm_num) hx9
  have hc9r : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1222127843/2500000000) := cos_encl2 _ (10667/2048) (isub (578886569/1250000000) (1222127843/2500000000) (imul_nn (4759548073/10000000000) (4760055851/10000000000) pt180.1 hd9.1 (by norm_num)) (imul_nx (-128455521/10000000000) (128455521/10000000000) pt180.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-545247299/625000000) := sin_encl2 _ (10667/2048) (iadd (-8863950209/10000000000) (-545247299/625000000) (imul_py (-1099302821/1250000000) (-351739377/400000000) pt180.2 hd9.1 (by norm_num)) (imul_px (-69527641/10000000000) (69527641/10000000000) pt180.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1222127843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-545247299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1517424173/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (203688071/1250000000) := imul_nn (1517424173/10000000000) (203688071/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-2954651479/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-285849241/1000000000) := imul_px (-2954651479/10000000000) (-285849241/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (-147932821/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (393689683/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-311230751/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (460326487/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (6508717282363624037/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (6508717282363624037/204800000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (95547/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (389/1024) (4037/262144) (by norm_num) hx10
  have hc10r : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344185709/10000000000) := cos_encl2 _ (389/1024) (isub (9228874967/10000000000) (9344185709/10000000000) (imul_nn (9285979711/10000000000) (1857416193/2000000000) pt181.1 hd10.1 (by norm_num)) (imul_px (-7138093/1250000000) (7138093/1250000000) pt181.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925568407/5000000000) := sin_encl2 _ (389/1024) (iadd (178232813/500000000) (1925568407/5000000000) (imul_nn (926919171/2500000000) (370811639/1000000000) pt181.2 hd10.1 (by norm_num)) (imul_px (-17877553/1250000000) (17877553/1250000000) pt181.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9344185709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925568407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2866394891/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (590978469/2000000000) := imul_nn (2866394891/10000000000) (590978469/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (276786513/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1217836957/10000000000) := imul_nn (276786513/2500000000) (1217836957/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2570529249/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (837145507/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (795915301/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (419540861/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (33890652838082533439/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33923024424291173661/1024000000000000000) := imul_nn (33890652838082533439/1024000000000000000) (33923024424291173661/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (881019/524288) (897669/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1737/1024) (8325/524288) (by norm_num) hx11
  have hc11r : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093940211/10000000000) := cos_encl2 _ (1737/1024) (isub (-352293547/2500000000) (-1093940211/10000000000) (imul_py (-250327219/2000000000) (-39108697/312500000) pt182.1 hd11.1 (by norm_num)) (imul_px (-157538093/10000000000) (157538093/10000000000) pt182.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9941235477/10000000000) := sin_encl2 _ (1737/1024) (iadd (396009443/400000000) (9941235477/10000000000) (imul_nn (9920110401/10000000000) (9921361151/10000000000) pt182.2 hd11.1 (by norm_num)) (imul_nx (-9937163/5000000000) (9937163/5000000000) pt182.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1093940211/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9941235477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-414924/9765625) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-323713717/10000000000) := imul_px (-414924/9765625) (-323713717/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2929631973/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (374674561/1250000000) := imul_nn (2929631973/10000000000) (374674561/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (2145647073/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3024868311/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1862773637/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1168889983/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp124 rp125 h1 h2
  have hx12r : (70240856269530909821/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35153974374563469271/1024000000000000000) := imul_nn (70240856269530909821/2048000000000000000) (35153974374563469271/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (188833/65536) (191007/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (5935/2048) (1087/65536) (by norm_num) hx12
  have hc12r : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9663307047/10000000000) := cos_encl2 _ (5935/2048) (isub (-2436166891/2500000000) (-9663307047/10000000000) (imul_py (-9704654757/10000000000) (-4851659927/5000000000) pt183.1 hd12.1 (by norm_num)) (imul_px (-40012807/10000000000) (40012807/10000000000) pt183.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (643341207/2500000000) := sin_encl2 _ (5935/2048) (iadd (225110429/1000000000) (643341207/2500000000) (imul_nn (1206034321/5000000000) (603100119/2500000000) pt183.2 hd12.1 (by norm_num)) (imul_nx (-628767/39062500) (628767/39062500) pt183.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9663307047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (643341207/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2813044913/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1367961247/5000000000) := imul_px (-2813044913/10000000000) (-1367961247/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (159335899/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (148573377/2000000000) := imul_nn (159335899/2500000000) (148573377/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-8342473/125000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (288945817/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (436289087/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5418426817/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (72503423487338751933/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3628633856002099721/102400000000000000) := imul_nn (72503423487338751933/2048000000000000000) (3628633856002099721/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4179521/1048576) (4215231/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4099/1024) (17855/1048576) (by norm_num) hx13
  have hc13r : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399006193/625000000) := cos_encl2 _ (4099/1024) (isub (-3321714499/5000000000) (-399006193/625000000) (imul_py (-6514236241/10000000000) (-1302658369/2000000000) pt184.1 hd13.1 (by norm_num)) (imul_nx (-129192757/10000000000) (129192757/10000000000) pt184.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3737559377/5000000000) := sin_encl2 _ (4099/1024) (iadd (-7698065633/10000000000) (-3737559377/5000000000) (imul_py (-7587142163/10000000000) (-474127639/625000000) pt184.2 hd13.1 (by norm_num)) (imul_nx (-11092347/1000000000) (11092347/1000000000) pt184.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-399006193/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3737559377/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1842556673/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1735501671/10000000000) := imul_px (-1842556673/10000000000) (-1735501671/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-427012081/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-203209269/1000000000) := imul_px (-427012081/2000000000) (-203209269/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2509954513/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-723277927/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (445566093/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3386334127/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp130 rp131 h1 h2
  have hx14r : (932477919202599793/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4666843005259962793/128000000000000000) := imul_nn (932477919202599793/25600000000000000) (4666843005259962793/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5252257/1048576) (5288799/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5147/1024) (18271/1048576) (by norm_num) hx14
  have hc14r : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325417531/1000000000) := cos_encl2 _ (5147/1024) (isub (2922251691/10000000000) (325417531/1000000000) (imul_nn (1543989537/5000000000) (3088447927/10000000000) pt185.1 hd14.1 (by norm_num)) (imul_nx (-165727383/10000000000) (165727383/10000000000) pt185.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4727932861/5000000000) := sin_encl2 _ (5147/1024) (iadd (-9564939427/10000000000) (-4727932861/5000000000) (imul_py (-2377781127/2500000000) (-9509680641/10000000000) pt185.2 hd14.1 (by norm_num)) (imul_px (-53814919/10000000000) (53814919/10000000000) pt185.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (325417531/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4727932861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (382533271/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (217428851/2500000000) := imul_nn (382533271/5000000000) (217428851/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-319542371/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2475613759/10000000000) := imul_px (-319542371/1250000000) (-2475613759/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1744887971/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-11536809/200000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-328508503/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (56920023/625000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp133 rp134 h1 h2
  have hx15r : (76548455034529627357/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149651508574240673/4000000000000000) := imul_nn (76548455034529627357/2048000000000000000) (149651508574240673/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3125307/524288) (3144133/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12245/2048) (9413/524288) (by norm_num) hx15
  have hc15r : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9594698577/10000000000) := cos_encl2 _ (12245/2048) (isub (9485612757/10000000000) (9594698577/10000000000) (imul_nn (9539386807/10000000000) (9540924527/10000000000) pt186.1 hd15.1 (by norm_num)) (imul_nx (-1075481/200000000) (1075481/200000000) pt186.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705835823/2500000000) := sin_encl2 _ (12245/2048) (iadd (-316641911/1000000000) (-705835823/2500000000) (imul_py (-599024513/2000000000) (-2994639837/10000000000) pt186.2 hd15.1 (by norm_num)) (imul_px (-34259309/2000000000) (34259309/2000000000) pt186.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9594698577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-705835823/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1198950581/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (99093677/400000000) := imul_nn (1198950581/5000000000) (99093677/400000000) hp15 hc15 (by norm_num)
  have hi15 : (-817566363/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-356861403/5000000000) := imul_px (-817566363/10000000000) (-356861403/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (653013191/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (76020059/400000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-573037433/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (98498781/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp136 rp137 h1 h2
  have hx16r : (39186382705762673407/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9805953163384710843/256000000000000000) := imul_nn (39186382705762673407/1024000000000000000) (9805953163384710843/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (596039/1048576) (634809/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (601/1024) (19385/1048576) (by norm_num) hx16
  have hc16r : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8428915947/10000000000) := cos_encl2 _ (601/1024) (isub (4111366741/5000000000) (8428915947/10000000000) (imul_nn (8325113277/10000000000) (1040817019/1250000000) pt187.1 hd16.1 (by norm_num)) (imul_px (-20475959/2000000000) (20475959/2000000000) pt187.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5691873949/10000000000) := sin_encl2 _ (601/1024) (iadd (5383062641/10000000000) (5691873949/10000000000) (imul_nn (5536995121/10000000000) (5537941469/10000000000) pt187.2 hd16.1 (by norm_num)) (imul_px (-481039/31250000) (481039/31250000) pt187.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8428915947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5691873949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (251454123/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (263403749/1250000000) := imul_nn (251454123/1250000000) (263403749/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (658463903/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (711484583/5000000000) := imul_nn (658463903/5000000000) (711484583/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (106585847/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4007731467/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8542647/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (202495841/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp139 rp140 h1 h2
  have hx17r : (20021610399102621673/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40081469178375949317/1024000000000000000) := imul_nn (20021610399102621673/512000000000000000) (40081469178375949317/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1473869/1048576) (1513139/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (2917/2048) (19635/1048576) (by norm_num) hx17
  have hc17r : (1274062071/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (822407629/5000000000) := cos_encl2 _ (2917/2048) (isub (1274062071/10000000000) (822407629/5000000000) (imul_nn (729655359/5000000000) (1459566611/10000000000) pt188.1 hd17.1 (by norm_num)) (imul_px (-185248647/10000000000) (185248647/10000000000) pt188.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (493192223/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9920240813/10000000000) := sin_encl2 _ (2917/2048) (iadd (493192223/500000000) (9920240813/10000000000) (imul_nn (4945587711/5000000000) (9892909851/10000000000) pt188.2 hd17.1 (by norm_num)) (imul_px (-13665481/5000000000) (13665481/5000000000) pt188.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1274062071/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (822407629/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (493192223/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9920240813/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (9445023/312500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (49865817/1250000000) := imul_nn (9445023/312500000) (49865817/1250000000) hp17 hc17 (by norm_num)
  have hi17 : (1169980523/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (601503311/2500000000) := imul_nn (1169980523/5000000000) (601503311/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2966886911/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4406658003/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1255406993/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1006494993/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp190 rp191 h1 h2
  have hx18r : (10212767310053037101/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2044504462948485391/51200000000000000) := imul_nn (10212767310053037101/256000000000000000) (2044504462948485391/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (575179/262144) (585269/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (4533/2048) (5045/262144) (by norm_num) hx18
  have hc18r : (-6146716417/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-182421009/312500000) := cos_encl2 _ (4533/2048) (isub (-6146716417/10000000000) (-182421009/312500000) (imul_py (-1498162309/2500000000) (-5991539469/10000000000) pt189.1 hd18.1 (by norm_num)) (imul_px (-154067181/10000000000) (154067181/10000000000) pt189.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7888695857/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8120837221/10000000000) := sin_encl2 _ (4533/2048) (iadd (7888695857/10000000000) (8120837221/10000000000) (imul_nn (8004025277/10000000000) (8005507801/10000000000) pt189.2 hd18.1 (by norm_num)) (imul_nx (-5766471/500000000) (5766471/500000000) pt189.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6146716417/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-182421009/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7888695857/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (8120837221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-181099473/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-672591703/5000000000) := imul_px (-181099473/1250000000) (-672591703/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1817866063/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (957050393/5000000000) := imul_nn (1817866063/10000000000) (957050393/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (1518091127/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (3061474597/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4328680049/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2970040379/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-1530737299/10000000000) (-186796369/2500000000) hM hS18 (by norm_num)
  have e2 := imul_nn (59745507297/10000000000) (82064768051/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-1629895257/625000000) (-6053325327/2500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (16068222943/5000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (57104281267/10000000000) := iadd (16068222943/5000000000) (57104281267/10000000000) (iadd (29107384999/5000000000) (3252703303/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20953067327/10000000000) (8459117407/2000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-2970040379/10000000000) (-2130522211/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (16360794567/5000000000) (8613453537/2500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-1137022461/1000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (313600957/250000000) := isub (-1137022461/1000000000) (313600957/250000000) (isub (11541794769/5000000000) (22632813707/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (662082457/10000000000) (181099473/2500000000) hM hr18 (by norm_num)
  have u2 := imul_nn (25090634767/10000000000) (3305515603/1250000000) hT hi18 (by norm_num)
  have hY := iadd (3219089653/1250000000) (6792130679/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-10007868143/5000000000) (-1856655241/1000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-957050393/10000000000) (-111841369/1250000000) hM hi18 (by norm_num)
  have hYI := isub (-9560502667/5000000000) (-17609502017/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1911200037003/10000000000) (-1862774326/9765625) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2158660889/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (51318233343/2000000000) (692234639/25000000) hw hr18 (by norm_num)
  have g2 := imul_nn (0) (413189451/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (51318233343/2000000000) (277307045051/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-7818647/250000000) (0) hwi hr18 (by norm_num)
  have g4 := imul_py (-45727868663/1250000000) (-173377240589/5000000000) hw hi18 (by norm_num)
  have hZI := isub (173220867649/5000000000) (45727868663/1250000000) g3 g4 (by norm_num)
  have hPR2 : (4935026649/2500000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (2844484473/625000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-24039417/250000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (23798165713/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4935026649/2500000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 18 σ t (1/2) (65/128) (14147/1024) (1977215/8388608) (4935026649/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

end RB2_H_c22
end EM

#print axioms EM.RB2_H_c22.tile0
#print axioms EM.RB2_H_c22.tile1
#print axioms EM.RB2_H_c22.tile2
#print axioms EM.RB2_H_c22.tile3
#print axioms EM.RB2_H_c22.tile4
#print axioms EM.RB2_H_c22.tile5
#print axioms EM.RB2_H_c22.tile6
#print axioms EM.RB2_H_c22.tile7
#print axioms EM.RB2_H_c22.tile8
#print axioms EM.RB2_H_c22.tile9
