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
namespace RB2_H_c23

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

theorem logb22 : (3091042453357373/1000000000000000) ≤ Real.log (((22:ℕ)):ℝ) ∧ Real.log (((22:ℕ)):ℝ) ≤ (3091042453359213/1000000000000000) :=
  log_next 21 (by norm_num) 40 (3044522437722481/1000000000000000) (19028265235777/6250000000000) (3091042453357373/1000000000000000) (3091042453359213/1000000000000000) logb21.1 logb21.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-4946088211/5000000000) ≤ Real.cos (6735/2048) ∧ Real.cos (6735/2048) ≤ (-9892176421/10000000000)) ∧ ((-5720817/39062500) ≤ Real.sin (6735/2048) ∧ Real.sin (6735/2048) ≤ (-1464529151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4294729493/5000000000) ≤ Real.cos (5333/2048) ∧ Real.cos (5333/2048) ≤ (-1717891797/2000000000)) ∧ ((2560331733/5000000000) ≤ Real.sin (5333/2048) ∧ Real.sin (5333/2048) ≤ (5120663467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1196562007/1250000000) ≤ Real.cos (601/2048) ∧ Real.cos (601/2048) ≤ (9572496057/10000000000)) ∧ ((180789493/625000000) ≤ Real.sin (601/2048) ∧ Real.sin (601/2048) ≤ (2892631889/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-486441973/500000000) ≤ Real.cos (27/8) ∧ Real.cos (27/8) ≤ (-9728839459/10000000000)) ∧ ((-3700701/16000000) ≤ Real.sin (27/8) ∧ Real.sin (27/8) ≤ (-578234531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9246780457/10000000000) ≤ Real.cos (3017/512) ∧ Real.cos (3017/512) ≤ (4623390229/5000000000)) ∧ ((-1903749667/5000000000) ≤ Real.sin (3017/512) ∧ Real.sin (3017/512) ≤ (-3807499333/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-831107633/5000000000) ≤ Real.cos (3559/2048) ∧ Real.cos (3559/2048) ≤ (-332443053/2000000000)) ∧ ((4930442181/5000000000) ≤ Real.sin (3559/2048) ∧ Real.sin (3559/2048) ≤ (9860884363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-9045647607/10000000000) ≤ Real.cos (917/256) ∧ Real.cos (917/256) ≤ (-4522823803/5000000000)) ∧ ((-85267249/200000000) ≤ Real.sin (917/256) ∧ Real.sin (917/256) ≤ (-4263362449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((95201117/200000000) ≤ Real.cos (10667/2048) ∧ Real.cos (10667/2048) ≤ (4760055851/10000000000)) ∧ ((-1099302821/1250000000) ≤ Real.sin (10667/2048) ∧ Real.sin (10667/2048) ≤ (-8794422567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((2321770241/2500000000) ≤ Real.cos (389/1024) ∧ Real.cos (389/1024) ≤ (1857416193/2000000000)) ∧ ((3708116389/10000000000) ≤ Real.sin (389/1024) ∧ Real.sin (389/1024) ≤ (370811639/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-250327219/2000000000) ≤ Real.cos (1737/1024) ∧ Real.cos (1737/1024) ≤ (-625818047/5000000000)) ∧ ((198427223/200000000) ≤ Real.sin (1737/1024) ∧ Real.sin (1737/1024) ≤ (9921361151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9704654757/10000000000) ≤ Real.cos (5935/2048) ∧ Real.cos (5935/2048) ≤ (-2426163689/2500000000)) ∧ ((96496019/400000000) ≤ Real.sin (5935/2048) ∧ Real.sin (5935/2048) ≤ (603100119/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-6514236241/10000000000) ≤ Real.cos (4099/1024) ∧ Real.cos (4099/1024) ≤ (-81427953/125000000)) ∧ ((-7587142163/10000000000) ≤ Real.sin (4099/1024) ∧ Real.sin (4099/1024) ≤ (-3793571081/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1544223963/5000000000) ≤ Real.cos (5147/1024) ∧ Real.cos (5147/1024) ≤ (3088447927/10000000000)) ∧ ((-2377781127/2500000000) ≤ Real.sin (5147/1024) ∧ Real.sin (5147/1024) ≤ (-9511124507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((4770462263/5000000000) ≤ Real.cos (12245/2048) ∧ Real.cos (12245/2048) ≤ (9540924527/10000000000)) ∧ ((-599024513/2000000000) ≤ Real.sin (12245/2048) ∧ Real.sin (12245/2048) ≤ (-748780641/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((8326536151/10000000000) ≤ Real.cos (601/1024) ∧ Real.cos (601/1024) ≤ (1040817019/1250000000)) ∧ ((1384485367/2500000000) ≤ Real.sin (601/1024) ∧ Real.sin (601/1024) ≤ (5537941469/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((145956661/1000000000) ≤ Real.cos (2917/2048) ∧ Real.cos (2917/2048) ≤ (1459566611/10000000000)) ∧ ((197858197/200000000) ≤ Real.sin (2917/2048) ∧ Real.sin (2917/2048) ≤ (9892909851/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 66 128 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 65 128 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-4952668733/5000000000) ≤ Real.cos (1679/512) ∧ Real.cos (1679/512) ≤ (-1981067493/2000000000)) ∧ ((-1372694323/10000000000) ≤ Real.sin (1679/512) ∧ Real.sin (1679/512) ≤ (-686347161/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 34 64 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 33 64 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-2129022723/2500000000) ≤ Real.cos (663/256) ∧ Real.cos (663/256) ≤ (-8516090891/10000000000)) ∧ ((131044353/250000000) ≤ Real.sin (663/256) ∧ Real.sin (663/256) ≤ (5241774121/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 34 64 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 33 64 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((9623190511/10000000000) ≤ Real.cos (141/512) ∧ Real.cos (141/512) ≤ (601449407/625000000)) ∧ ((543845727/2000000000) ≤ Real.sin (141/512) ∧ Real.sin (141/512) ≤ (679807159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 34 64 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 33 64 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-9776282443/10000000000) ≤ Real.cos (1717/512) ∧ Real.cos (1717/512) ≤ (-4888141221/5000000000)) ∧ ((-525850597/2500000000) ≤ Real.sin (1717/512) ∧ Real.sin (1717/512) ≤ (-2103402387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 34 64 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 33 64 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((9155010773/10000000000) ≤ Real.cos (3005/512) ∧ Real.cos (3005/512) ≤ (4577505387/5000000000)) ∧ ((-4023155197/10000000000) ≤ Real.sin (3005/512) ∧ Real.sin (3005/512) ≤ (-1005788799/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 34 64 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 33 64 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-1411332377/10000000000) ≤ Real.cos (3507/2048) ∧ Real.cos (3507/2048) ≤ (-176416547/1250000000)) ∧ ((4949953053/5000000000) ≤ Real.sin (3507/2048) ∧ Real.sin (3507/2048) ≤ (9899906107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 34 64 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 33 64 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((-9158827981/10000000000) ≤ Real.cos (455/128) ∧ Real.cos (455/128) ≤ (-457941399/500000000)) ∧ ((-2007228813/5000000000) ≤ Real.sin (455/128) ∧ Real.sin (455/128) ≤ (-32115661/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 34 64 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 33 64 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((4500400959/10000000000) ≤ Real.cos (10607/2048) ∧ Real.cos (10607/2048) ≤ (14063753/31250000)) ∧ ((-4465041747/5000000000) ≤ Real.sin (10607/2048) ∧ Real.sin (10607/2048) ≤ (-8930083493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 34 64 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 33 64 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((9174869/9765625) ≤ Real.cos (179/512) ∧ Real.cos (179/512) ≤ (9395065857/10000000000)) ∧ ((856327097/2500000000) ≤ Real.sin (179/512) ∧ Real.sin (179/512) ≤ (3425308389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 34 64 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 33 64 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-468085831/5000000000) ≤ Real.cos (3409/2048) ∧ Real.cos (3409/2048) ≤ (-936171661/10000000000)) ∧ ((4978041347/5000000000) ≤ Real.sin (3409/2048) ∧ Real.sin (3409/2048) ≤ (1991216539/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 34 64 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 33 64 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-1923844259/2000000000) ≤ Real.cos (5867/2048) ∧ Real.cos (5867/2048) ≤ (-4809610647/5000000000)) ∧ ((2733236487/10000000000) ≤ Real.sin (5867/2048) ∧ Real.sin (5867/2048) ≤ (341654561/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 34 64 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 33 64 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-6766112533/10000000000) ≤ Real.cos (8129/2048) ∧ Real.cos (8129/2048) ≤ (-1691528133/2500000000)) ∧ ((-3681702093/5000000000) ≤ Real.sin (8129/2048) ∧ Real.sin (8129/2048) ≤ (-1472680837/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 34 64 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 33 64 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((2756926837/10000000000) ≤ Real.cos (10223/2048) ∧ Real.cos (10223/2048) ≤ (1378463419/5000000000)) ∧ ((-2403114573/2500000000) ≤ Real.sin (10223/2048) ∧ Real.sin (10223/2048) ≤ (-9612458291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 34 64 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 33 64 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((4714063503/5000000000) ≤ Real.cos (3043/512) ∧ Real.cos (3043/512) ≤ (9428127007/10000000000)) ∧ ((-3333229839/10000000000) ≤ Real.sin (3043/512) ∧ Real.sin (3043/512) ≤ (-1666614919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 34 64 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 33 64 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((68169273/80000000) ≤ Real.cos (141/256) ∧ Real.cos (141/256) ≤ (4260579563/5000000000)) ∧ ((5233531041/10000000000) ≤ Real.sin (141/256) ∧ Real.sin (141/256) ≤ (2616765521/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 34 64 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 33 64 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((1830397721/10000000000) ≤ Real.cos (355/256) ∧ Real.cos (355/256) ≤ (915198861/5000000000)) ∧ ((9831055089/10000000000) ≤ Real.sin (355/256) ∧ Real.sin (355/256) ≤ (983105509/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 34 64 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 33 64 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-710434989/1250000000) ≤ Real.cos (4455/2048) ∧ Real.cos (4455/2048) ≤ (-5683479911/10000000000)) ∧ ((8227882843/10000000000) ≤ Real.sin (4455/2048) ∧ Real.sin (4455/2048) ≤ (2056970711/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 34 64 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 33 64 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((-2439631219/2500000000) ≤ Real.cos (5983/2048) ∧ Real.cos (5983/2048) ≤ (-78068199/80000000)) ∧ ((2184305897/10000000000) ≤ Real.sin (5983/2048) ∧ Real.sin (5983/2048) ≤ (1092152949/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (17/32) 34 64 (3510603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 33 64 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-2208984911/2500000000) ≤ Real.cos (929/256) ∧ Real.cos (929/256) ≤ (-8835939643/10000000000)) ∧ ((-4682538907/10000000000) ≤ Real.sin (929/256) ∧ Real.sin (929/256) ≤ (-2341269453/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (17/32) 34 64 (427029/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 33 64 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-3987403683/10000000000) ≤ Real.cos (8811/2048) ∧ Real.cos (8811/2048) ≤ (-1993701841/5000000000)) ∧ ((-573164911/625000000) ≤ Real.sin (8811/2048) ∧ Real.sin (8811/2048) ≤ (-366825543/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 21 (by norm_num) (17/32) 34 64 (1664411/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((21:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (54547/262144) :=
  rpow_hi 21 (by norm_num) (33/64) 33 64 (54547/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((2293975441/10000000000) ≤ Real.cos (10125/2048) ∧ Real.cos (10125/2048) ≤ (1146987721/5000000000)) ∧ ((-486666407/500000000) ≤ Real.sin (10125/2048) ∧ Real.sin (10125/2048) ≤ (-9733328139/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 22 (by norm_num) (17/32) 34 64 (1623781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((22:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1704133/8388608) :=
  rpow_hi 22 (by norm_num) (33/64) 33 64 (1704133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp133 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 67 128 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 66 128 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 67 128 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 66 128 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 67 128 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 66 128 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 68 128 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 67 128 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 68 128 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 67 128 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt175 : ((-9878922679/10000000000) ≤ Real.cos (6753/2048) ∧ Real.cos (6753/2048) ≤ (-4939461339/5000000000)) ∧ ((-193926803/1250000000) ≤ Real.sin (6753/2048) ∧ Real.sin (6753/2048) ≤ (-1551414423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp176 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt178 : ((-8663544489/10000000000) ≤ Real.cos (5363/2048) ∧ Real.cos (5363/2048) ≤ (-1082943061/1250000000)) ∧ ((998859287/2000000000) ≤ Real.sin (5363/2048) ∧ Real.sin (5363/2048) ≤ (1248574109/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp179 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt181 : ((951717951/1000000000) ≤ Real.cos (639/2048) ∧ Real.cos (639/2048) ≤ (9517179511/10000000000)) ∧ ((3069738451/10000000000) ≤ Real.sin (639/2048) ∧ Real.sin (639/2048) ≤ (767434613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp182 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt184 : ((-967813603/1000000000) ≤ Real.cos (6955/2048) ∧ Real.cos (6955/2048) ≤ (-9678136029/10000000000)) ∧ ((-629170237/2500000000) ≤ Real.sin (6955/2048) ∧ Real.sin (6955/2048) ≤ (-2516680947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp185 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt187 : ((1866694193/2000000000) ≤ Real.cos (3029/512) ∧ Real.cos (3029/512) ≤ (4666735483/5000000000)) ∧ ((-897438011/2500000000) ≤ Real.sin (3029/512) ∧ Real.sin (3029/512) ≤ (-3589752043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp188 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt190 : ((-479204777/2500000000) ≤ Real.cos (903/512) ∧ Real.cos (903/512) ≤ (-1916819107/10000000000)) ∧ ((981457103/1000000000) ≤ Real.sin (903/512) ∧ Real.sin (903/512) ≤ (9814571031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp191 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt193 : ((-22314261/25000000) ≤ Real.cos (231/64) ∧ Real.cos (231/64) ≤ (-8925704399/10000000000)) ∧ ((-2254539919/5000000000) ≤ Real.sin (231/64) ∧ Real.sin (231/64) ≤ (-4509079837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp194 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt196 : ((2505700311/5000000000) ≤ Real.cos (5363/1024) ∧ Real.cos (5363/1024) ≤ (5011400623/10000000000)) ∧ ((-8653661873/10000000000) ≤ Real.sin (5363/1024) ∧ Real.sin (5363/1024) ≤ (-540853867/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp197 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt199 : ((9168637161/10000000000) ≤ Real.cos (841/2048) ∧ Real.cos (841/2048) ≤ (4584318581/5000000000)) ∧ ((3992003581/10000000000) ≤ Real.sin (841/2048) ∧ Real.sin (841/2048) ≤ (1996001791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp200 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt202 : ((-782919919/5000000000) ≤ Real.cos (3539/2048) ∧ Real.cos (3539/2048) ≤ (-1565839837/10000000000)) ∧ ((395065859/400000000) ≤ Real.sin (3539/2048) ∧ Real.sin (3539/2048) ≤ (2469161619/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp203 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt205 : ((-9778369191/10000000000) ≤ Real.cos (3001/1024) ∧ Real.cos (3001/1024) ≤ (-977836919/1000000000)) ∧ ((1046840003/5000000000) ≤ Real.sin (3001/1024) ∧ Real.sin (3001/1024) ≤ (2093680007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp206 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt208 : ((-6254966269/10000000000) ≤ Real.cos (8267/2048) ∧ Real.cos (8267/2048) ≤ (-1563741567/2500000000)) ∧ ((-1950567177/2500000000) ≤ Real.sin (8267/2048) ∧ Real.sin (8267/2048) ≤ (-7802268707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp209 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt211 : ((3416257481/10000000000) ≤ Real.cos (10365/2048) ∧ Real.cos (10365/2048) ≤ (1708128741/5000000000)) ∧ ((-587397547/625000000) ≤ Real.sin (10365/2048) ∧ Real.sin (10365/2048) ≤ (-9398360751/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp212 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt214 : ((4820800637/5000000000) ≤ Real.cos (6159/1024) ∧ Real.cos (6159/1024) ≤ (385664051/400000000)) ∧ ((-2653210293/10000000000) ≤ Real.sin (6159/1024) ∧ Real.sin (6159/1024) ≤ (-663302573/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp215 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt217 : ((2029548313/2500000000) ≤ Real.cos (1277/2048) ∧ Real.cos (1277/2048) ≤ (8118193253/10000000000)) ∧ ((5839087113/10000000000) ≤ Real.sin (1277/2048) ∧ Real.sin (1277/2048) ≤ (2919543557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp218 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 65 128 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 64 128 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt220 : ((109152629/1000000000) ≤ Real.cos (2993/2048) ∧ Real.cos (2993/2048) ≤ (1091526291/10000000000)) ∧ ((4970125007/5000000000) ≤ Real.sin (2993/2048) ∧ Real.sin (2993/2048) ≤ (1988050003/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp221 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 65 128 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 64 128 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt223 : ((-6293127041/10000000000) ≤ Real.cos (4611/2048) ∧ Real.cos (4611/2048) ≤ (-9833011/15625000)) ∧ ((3885760931/5000000000) ≤ Real.sin (4611/2048) ∧ Real.sin (4611/2048) ≤ (7771521863/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp224 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 65 128 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 64 128 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt226 : ((-9898542121/10000000000) ≤ Real.cos (3071/1024) ∧ Real.cos (3071/1024) ≤ (-247463553/250000000)) ∧ ((1420867301/10000000000) ≤ Real.sin (3071/1024) ∧ Real.sin (3071/1024) ≤ (710433651/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp227 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 65 128 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 64 128 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 66 128 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 65 128 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 66 128 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 65 128 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt233 : ((-2466026187/2500000000) ≤ Real.cos (1693/512) ∧ Real.cos (1693/512) ≤ (-9864104747/10000000000)) ∧ ((-1642996507/10000000000) ≤ Real.sin (1693/512) ∧ Real.sin (1693/512) ≤ (-821498253/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((-8735771031/10000000000) ≤ Real.cos (5393/2048) ∧ Real.cos (5393/2048) ≤ (-873577103/1000000000)) ∧ ((4866857763/10000000000) ≤ Real.sin (5393/2048) ∧ Real.sin (5393/2048) ≤ (1216714441/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((9460170247/10000000000) ≤ Real.cos (169/512) ∧ Real.cos (169/512) ≤ (1182521281/1250000000)) ∧ ((3241169369/10000000000) ≤ Real.sin (169/512) ∧ Real.sin (169/512) ≤ (324116937/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-9621837349/10000000000) ≤ Real.cos (6999/2048) ∧ Real.cos (6999/2048) ≤ (-2405459337/2500000000)) ∧ ((-340501607/1250000000) ≤ Real.sin (6999/2048) ∧ Real.sin (6999/2048) ≤ (-544802571/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((235416977/250000000) ≤ Real.cos (12165/2048) ∧ Real.cos (12165/2048) ≤ (9416679081/10000000000)) ∧ ((-3365435349/10000000000) ≤ Real.sin (12165/2048) ∧ Real.sin (12165/2048) ≤ (-841358837/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((-1085069647/5000000000) ≤ Real.cos (3665/2048) ∧ Real.cos (3665/2048) ≤ (-2170139293/10000000000)) ∧ ((9761685071/10000000000) ≤ Real.sin (3665/2048) ∧ Real.sin (3665/2048) ≤ (610105317/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-8799088031/10000000000) ≤ Real.cos (931/256) ∧ Real.cos (931/256) ≤ (-879908803/1000000000)) ∧ ((-1187856521/2500000000) ≤ Real.sin (931/256) ∧ Real.sin (931/256) ≤ (-4751426083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((328661659/625000000) ≤ Real.cos (10785/2048) ∧ Real.cos (10785/2048) ≤ (1051717309/2000000000)) ∧ ((-8505719697/10000000000) ≤ Real.sin (10785/2048) ∧ Real.sin (10785/2048) ≤ (-531607481/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((9043602829/10000000000) ≤ Real.cos (903/2048) ∧ Real.cos (903/2048) ≤ (904360283/1000000000)) ∧ ((266731137/625000000) ≤ Real.sin (903/2048) ∧ Real.sin (903/2048) ≤ (4267698193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((-1873670299/10000000000) ≤ Real.cos (3603/2048) ∧ Real.cos (3603/2048) ≤ (-936835149/5000000000)) ∧ ((1964579951/2000000000) ≤ Real.sin (3603/2048) ∧ Real.sin (3603/2048) ≤ (2455724939/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((-9841619151/10000000000) ≤ Real.cos (6069/2048) ∧ Real.cos (6069/2048) ≤ (-196832383/200000000)) ∧ ((1772718953/10000000000) ≤ Real.sin (6069/2048) ∧ Real.sin (6069/2048) ≤ (886359477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((-1196937151/2000000000) ≤ Real.cos (8337/2048) ∧ Real.cos (8337/2048) ≤ (-2992342877/5000000000)) ∧ ((-1602292563/2000000000) ≤ Real.sin (8337/2048) ∧ Real.sin (8337/2048) ≤ (-4005731407/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((1872244789/5000000000) ≤ Real.cos (10437/2048) ∧ Real.cos (10437/2048) ≤ (3744489579/10000000000)) ∧ ((-9272475279/10000000000) ≤ Real.sin (10437/2048) ∧ Real.sin (10437/2048) ≤ (-4636237639/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((9730029351/10000000000) ≤ Real.cos (12391/2048) ∧ Real.cos (12391/2048) ≤ (1216253669/1250000000)) ∧ ((-576981847/2500000000) ≤ Real.sin (12391/2048) ∧ Real.sin (12391/2048) ≤ (-2307927387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((7898964223/10000000000) ≤ Real.cos (169/256) ∧ Real.cos (169/256) ≤ (30855329/39062500)) ∧ ((6132402807/10000000000) ≤ Real.sin (169/256) ∧ Real.sin (169/256) ≤ (766550351/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((717112839/10000000000) ≤ Real.cos (1535/1024) ∧ Real.cos (1535/1024) ≤ (17927821/250000000)) ∧ ((2493563579/2500000000) ≤ Real.sin (1535/1024) ∧ Real.sin (1535/1024) ≤ (9974254317/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((-263379101/400000000) ≤ Real.cos (4689/2048) ∧ Real.cos (4689/2048) ≤ (-1646119381/2500000000)) ∧ ((7526264393/10000000000) ≤ Real.sin (4689/2048) ∧ Real.sin (4689/2048) ≤ (3763132197/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-62162337/62500000) ≤ Real.cos (6221/2048) ∧ Real.cos (6221/2048) ≤ (-9945973919/10000000000)) ∧ ((1038076483/10000000000) ≤ Real.sin (6221/2048) ∧ Real.sin (6221/2048) ≤ (259519121/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt251 : ((-8219523239/10000000000) ≤ Real.cos (7675/2048) ∧ Real.cos (7675/2048) ≤ (-4109761619/5000000000)) ∧ ((-5695562987/10000000000) ≤ Real.sin (7675/2048) ∧ Real.sin (7675/2048) ≤ (-2847781493/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp252 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 65 128 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 64 128 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt254 : ((-2859768511/10000000000) ≤ Real.cos (9057/2048) ∧ Real.cos (9057/2048) ≤ (-285976851/1000000000)) ∧ ((-1916473053/2000000000) ≤ Real.sin (9057/2048) ∧ Real.sin (9057/2048) ≤ (-598897829/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp255 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 65 128 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 64 128 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt257 : ((3462107007/10000000000) ≤ Real.cos (10375/2048) ∧ Real.cos (10375/2048) ≤ (27047711/78125000)) ∧ ((-9381567837/10000000000) ≤ Real.sin (10375/2048) ∧ Real.sin (10375/2048) ≤ (-2345391959/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp258 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 65 128 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 64 128 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 66 128 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 65 128 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 66 128 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 65 128 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 67 128 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 66 128 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 67 128 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 66 128 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 68 128 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 67 128 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28267/2048) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28267/2048) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9796595676430824369/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (9796595676430824369/1024000000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3443315/1048576) (3453325/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6735/2048) (5005/1048576) (by norm_num) hx2
  have hc2r : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885073331/10000000000) := cos_encl2 _ (6735/2048) (isub (-395966673/400000000) (-9885073331/10000000000) (imul_py (-4946088211/5000000000) (-4946031867/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-6990403/10000000000) (6990403/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354323931/2500000000) := sin_encl2 _ (6735/2048) (iadd (-302349179/2000000000) (-354323931/2500000000) (imul_py (-5720817/39062500) (-1464512467/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-47216743/10000000000) (47216743/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885073331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-354323931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1740491651/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-216078347/312500000) := imul_px (-1740491651/2500000000) (-216078347/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-265798239/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-495691889/5000000000) := imul_px (-265798239/2500000000) (-495691889/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (759508349/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (96421653/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-265798239/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-495691889/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15527236781877560263/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (15527236781877560263/1024000000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1361353/524288) (1369143/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5333/2048) (3895/524288) (by norm_num) hx3
  have hc3r : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8551179911/10000000000) := cos_encl2 _ (5333/2048) (isub (-345100041/400000000) (-8551179911/10000000000) (imul_py (-4294729493/5000000000) (-171784439/200000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-38042039/10000000000) (38042039/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2592237807/5000000000) := sin_encl2 _ (5333/2048) (iadd (5056710009/10000000000) (2592237807/5000000000) (imul_nn (1280130539/2500000000) (5120663467/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-63812147/10000000000) (63812147/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8551179911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2592237807/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4938522263/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4852999963/10000000000) := imul_px (-4938522263/10000000000) (-4852999963/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2869804371/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1483839189/5000000000) := imul_nn (2869804371/10000000000) (1483839189/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1900488867/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1767507067/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (361322283/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (9881473/50000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19593191352874792893/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (19593191352874792893/1024000000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (298019/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (601/2048) (9693/1048576) (by norm_num) hx4
  have hc4r : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799617723/5000000000) := cos_encl2 _ (601/2048) (isub (9545347677/10000000000) (4799617723/5000000000) (imul_nn (4786043533/5000000000) (9572496057/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-26739389/10000000000) (26739389/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981119709/10000000000) := sin_encl2 _ (601/2048) (iadd (2804020479/10000000000) (2981119709/10000000000) (imul_nn (2892508299/10000000000) (2892631889/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-4424391/500000000) (4424391/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4799617723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981119709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2335201949/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4747918007/10000000000) := imul_nn (2335201949/5000000000) (4747918007/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (274393529/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (368626023/2500000000) := imul_nn (274393529/2000000000) (368626023/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2769915031/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (149020547/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (158928953/500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (862699673/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45493981470748331589/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (45493981470748331589/2048000000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (881931/262144) (887541/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (27/8) (2805/262144) (by norm_num) hx5
  have hc5r : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703533547/10000000000) := cos_encl2 _ (27/8) (isub (-9753588421/10000000000) (-9703533547/10000000000) (imul_py (-486441973/500000000) (-2432070627/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-24748961/10000000000) (24748961/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104352467/5000000000) := sin_encl2 _ (27/8) (iadd (-483407781/2000000000) (-1104352467/5000000000) (imul_py (-3700701/16000000) (-1156402857/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5205039/500000000) (5205039/500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703533547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1104352467/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4307436617/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4231782757/10000000000) := imul_px (-4307436617/10000000000) (-4231782757/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-533713411/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-963232559/10000000000) := imul_px (-533713411/5000000000) (-963232559/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-768760793/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1251371817/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1055576119/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2487566133/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50647664916643029307/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (50647664916643029307/2048000000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3083205/524288) (3095611/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3017/512) (6203/524288) (by norm_num) hx6
  have hc6r : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9291828063/10000000000) := cos_encl2 _ (3017/512) (isub (9201085673/10000000000) (9291828063/10000000000) (imul_nn (4623066639/5000000000) (4623390229/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-9009521/2000000000) (9009521/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739566313/2000000000) := sin_encl2 _ (3017/512) (iadd (-489612577/1250000000) (-739566313/2000000000) (imul_py (-1903749667/5000000000) (-3807232847/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-54700641/5000000000) (54700641/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9291828063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-739566313/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (228288853/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1870321993/5000000000) := imul_nn (228288853/625000000) (1870321993/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-394210123/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-146795499/1000000000) := imul_px (-394210123/2500000000) (-146795499/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1057550031/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2489272169/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (267155873/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1019611143/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55005042183320131193/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (55005042183320131193/2048000000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1808517/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3559/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-766661213/5000000000) := cos_encl2 _ (3559/2048) (isub (-895483209/5000000000) (-766661213/5000000000) (imul_py (-831107633/5000000000) (-831036789/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-8046947/625000000) (8046947/625000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9882587501/10000000000) := sin_encl2 _ (3559/2048) (iadd (9838340687/10000000000) (9882587501/10000000000) (imul_nn (394401753/400000000) (9860884363/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-10851569/5000000000) (10851569/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-766661213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9882587501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-666708957/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-140546379/2500000000) := imul_px (-666708957/10000000000) (-140546379/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (112724429/312500000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3678912977/10000000000) := imul_nn (112724429/312500000) (3678912977/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (289678221/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1927086653/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2070746737/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (117463103/250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58779574058637494567/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (58779574058637494567/2048000000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3741549/1048576) (3770515/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (917/256) (14483/1048576) (by norm_num) hx8
  have hc8r : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2246474733/2500000000) := cos_encl2 _ (917/256) (isub (-9104533447/10000000000) (-2246474733/2500000000) (imul_py (-9045647607/10000000000) (-2261196193/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-736073/125000000) (736073/125000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4138016707/10000000000) := sin_encl2 _ (917/256) (iadd (-1097075381/2500000000) (-4138016707/10000000000) (imul_py (-85267249/200000000) (-4262955781/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-62469537/5000000000) (62469537/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2246474733/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4138016707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3167068623/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-30754281/100000000) := imul_px (-3167068623/10000000000) (-30754281/100000000) hp8 hc8 (by norm_num)
  have hi8 : (-1526497997/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1416238147/10000000000) := imul_px (-1526497997/10000000000) (-1416238147/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-859338759/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1148341447/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2614995477/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3282285973/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15527236781884118207/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (15527236781884118207/512000000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1361547/262144) (1369205/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10667/2048) (3829/262144) (by norm_num) hx9
  have hc9r : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1222127843/2500000000) := cos_encl2 _ (10667/2048) (isub (578886569/1250000000) (1222127843/2500000000) (imul_nn (4759548073/10000000000) (4760055851/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-128455521/10000000000) (128455521/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-545247299/625000000) := sin_encl2 _ (10667/2048) (iadd (-8863950209/10000000000) (-545247299/625000000) (imul_py (-1099302821/1250000000) (-351739377/400000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-69527641/10000000000) (69527641/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1222127843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-545247299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1491598649/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1601771503/10000000000) := imul_nn (1491598649/10000000000) (1601771503/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-290436531/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2809842821/10000000000) := imul_px (-290436531/1000000000) (-2809842821/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-227078869/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (56678757/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-289369833/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (29527697/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6508717282363624037/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (6508717282363624037/204800000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (95547/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (389/1024) (4037/262144) (by norm_num) hx10
  have hc10r : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344185709/10000000000) := cos_encl2 _ (389/1024) (isub (9228874967/10000000000) (9344185709/10000000000) (imul_nn (9285979711/10000000000) (1857416193/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-7138093/1250000000) (7138093/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925568407/5000000000) := sin_encl2 _ (389/1024) (iadd (178232813/500000000) (1925568407/5000000000) (imul_nn (926919171/2500000000) (370811639/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-17877553/1250000000) (17877553/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9344185709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925568407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1407646327/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2902212023/10000000000) := imul_nn (1407646327/5000000000) (2902212023/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (217481559/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1196125153/10000000000) := imul_nn (217481559/2000000000) (1196125153/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (517642757/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3355642079/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (399018981/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (333713661/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33890652838082533439/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33923024424291173661/1024000000000000000) := imul_nn (33890652838082533439/1024000000000000000) (33923024424291173661/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (881019/524288) (897669/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1737/1024) (8325/524288) (by norm_num) hx11
  have hc11r : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093940211/10000000000) := cos_encl2 _ (1737/1024) (isub (-352293547/2500000000) (-1093940211/10000000000) (imul_py (-250327219/2000000000) (-39108697/312500000) pt27.1 hd11.1 (by norm_num)) (imul_px (-157538093/10000000000) (157538093/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9941235477/10000000000) := sin_encl2 _ (1737/1024) (iadd (396009443/400000000) (9941235477/10000000000) (imul_nn (9920110401/10000000000) (9921361151/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-9937163/5000000000) (9937163/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1093940211/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9941235477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-83399343/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-317705893/10000000000) := imul_px (-83399343/2000000000) (-317705893/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (359407593/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (294176729/1000000000) := imul_nn (359407593/1250000000) (294176729/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (217121707/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1518968093/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1836649353/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (922067119/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70240856269530909821/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35153974374563469271/1024000000000000000) := imul_nn (70240856269530909821/2048000000000000000) (35153974374563469271/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (188833/65536) (191007/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (5935/2048) (1087/65536) (by norm_num) hx12
  have hc12r : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9663307047/10000000000) := cos_encl2 _ (5935/2048) (isub (-2436166891/2500000000) (-9663307047/10000000000) (imul_py (-9704654757/10000000000) (-4851659927/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-40012807/10000000000) (40012807/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (643341207/2500000000) := sin_encl2 _ (5935/2048) (iadd (225110429/1000000000) (643341207/2500000000) (imul_nn (1206034321/5000000000) (603100119/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-628767/39062500) (628767/39062500) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9663307047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (643341207/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-344870073/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-536664261/2000000000) := imul_px (-344870073/1250000000) (-536664261/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (156272487/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (145716867/2000000000) := imul_nn (156272487/2500000000) (145716867/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-293871757/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (354614881/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2149194327/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (533891993/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72503423487338751933/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3628633856002099721/102400000000000000) := imul_nn (72503423487338751933/2048000000000000000) (3628633856002099721/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4179521/1048576) (4215231/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4099/1024) (17855/1048576) (by norm_num) hx13
  have hc13r : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399006193/625000000) := cos_encl2 _ (4099/1024) (isub (-3321714499/5000000000) (-399006193/625000000) (imul_py (-6514236241/10000000000) (-1302658369/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-129192757/10000000000) (129192757/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3737559377/5000000000) := sin_encl2 _ (4099/1024) (iadd (-7698065633/10000000000) (-3737559377/5000000000) (imul_py (-7587142163/10000000000) (-474127639/625000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11092347/1000000000) (11092347/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-399006193/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3737559377/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1806001851/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-850535261/5000000000) := imul_px (-1806001851/10000000000) (-850535261/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2092702547/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1991777381/10000000000) := imul_px (-2092702547/10000000000) (-1991777381/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-478749073/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1346455641/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2205686107/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3347142549/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (932477919202599793/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4666843005259962793/128000000000000000) := imul_nn (932477919202599793/25600000000000000) (4666843005259962793/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5252257/1048576) (5288799/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5147/1024) (18271/1048576) (by norm_num) hx14
  have hc14r : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325417531/1000000000) := cos_encl2 _ (5147/1024) (isub (2922251691/10000000000) (325417531/1000000000) (imul_nn (1543989537/5000000000) (3088447927/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-165727383/10000000000) (165727383/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4727932861/5000000000) := sin_encl2 _ (5147/1024) (iadd (-9564939427/10000000000) (-4727932861/5000000000) (imul_py (-2377781127/2500000000) (-9509680641/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-53814919/10000000000) (53814919/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (325417531/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4727932861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (374727143/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (851967507/10000000000) := imul_nn (374727143/5000000000) (851967507/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-626043223/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-606273847/2500000000) := imul_px (-626043223/2500000000) (-606273847/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1644291079/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-247244067/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-59697357/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (922047161/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76548455034529627357/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149651508574240673/4000000000000000) := imul_nn (76548455034529627357/2048000000000000000) (149651508574240673/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3125307/524288) (3144133/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12245/2048) (9413/524288) (by norm_num) hx15
  have hc15r : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9594698577/10000000000) := cos_encl2 _ (12245/2048) (isub (9485612757/10000000000) (9594698577/10000000000) (imul_nn (9539386807/10000000000) (9540924527/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-1075481/200000000) (1075481/200000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705835823/2500000000) := sin_encl2 _ (12245/2048) (iadd (-316641911/1000000000) (-705835823/2500000000) (imul_py (-599024513/2000000000) (-2994639837/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-34259309/2000000000) (34259309/2000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9594698577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-705835823/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2347702749/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2425480207/10000000000) := imul_nn (2347702749/10000000000) (2425480207/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-160090217/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-69878151/1000000000) := imul_px (-160090217/2000000000) (-69878151/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (70341167/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1930992073/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-109893787/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (223265651/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39186382705762673407/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9805953163384710843/256000000000000000) := imul_nn (39186382705762673407/1024000000000000000) (9805953163384710843/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (596039/1048576) (634809/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (601/1024) (19385/1048576) (by norm_num) hx16
  have hc16r : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8428915947/10000000000) := cos_encl2 _ (601/1024) (isub (4111366741/5000000000) (8428915947/10000000000) (imul_nn (8325113277/10000000000) (1040817019/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-20475959/2000000000) (20475959/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5691873949/10000000000) := sin_encl2 _ (601/1024) (iadd (5383062641/10000000000) (5691873949/10000000000) (imul_nn (5536995121/10000000000) (5537941469/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-481039/31250000) (481039/31250000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8428915947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5691873949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (984264013/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (515519141/2500000000) := imul_nn (984264013/5000000000) (515519141/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (644354441/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1392477983/10000000000) := imul_nn (644354441/5000000000) (1392477983/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (166996231/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3993068637/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (47442753/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (807871817/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20021610399102621673/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40081469178375949317/1024000000000000000) := imul_nn (20021610399102621673/512000000000000000) (40081469178375949317/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1473869/1048576) (1513139/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (2917/2048) (19635/1048576) (by norm_num) hx17
  have hc17r : (1274062071/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (822407629/5000000000) := cos_encl2 _ (2917/2048) (isub (1274062071/10000000000) (822407629/5000000000) (imul_nn (729655359/5000000000) (1459566611/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-185248647/10000000000) (185248647/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (493192223/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9920240813/10000000000) := sin_encl2 _ (2917/2048) (iadd (493192223/500000000) (9920240813/10000000000) (imul_nn (4945587711/5000000000) (9892909851/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-13665481/5000000000) (13665481/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1274062071/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (822407629/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (493192223/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9920240813/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (147812117/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (390193549/10000000000) := imul_nn (147812117/5000000000) (390193549/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1144367899/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (73541959/312500000) := imul_nn (1144367899/5000000000) (73541959/312500000) hp17 hs17 (by norm_num)
  have hS17 : (296756393/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2191631093/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (247850681/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1984543161/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1078693429/5000000000) (-718706889/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (4276120117/1250000000) (27417316503/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (2512805989/5000000000) (6633290333/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (4634648257/1250000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (60030509561/10000000000) := iadd (4634648257/1250000000) (60030509561/10000000000) (iadd (16025787039/5000000000) (13349304807/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2047952383/500000000) (60556650533/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-78141387/400000000) (-75032921/625000000) hM hI17 (by norm_num)
  have f3 := icmul (19454254283/5000000000) (1250213303/312500000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (21527487/100000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (11800838321/5000000000) := isub (21527487/100000000) (11800838321/5000000000) (isub (10539893599/2500000000) (7813773151/1250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-48012097/2500000000) (-35798247/2500000000) hM hr17 (by norm_num)
  have u2 := imul_nn (31589694727/10000000000) (32512440437/10000000000) hT hi17 (by norm_num)
  have hY := iadd (31397646339/10000000000) (32369247449/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1020069607/2500000000) (5390691541/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-231657171/2000000000) (-554303201/5000000000) hM hi17 (by norm_num)
  have hYI := isub (518888483/1000000000) (1637244349/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-19111988163/100000000) (-11921748057/62500000) hm hsq (by norm_num)
  have hwi := imul_nn (269575119/1250000000) (2158660889/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-37286872449/5000000000) (-14097430549/2500000000) hw hr17 (by norm_num)
  have g2 := imul_nn (24679449/500000000) (254003441/2500000000) hwi hi17 (by norm_num)
  have hZ := iadd (-37040077959/5000000000) (-3460856777/625000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1275087/200000000) (168459111/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-224885287983/5000000000) (-109142926211/2500000000) hw hi17 (by norm_num)
  have hZI := isub (218317729597/5000000000) (449939035077/10000000000) g3 g4 (by norm_num)
  have hPR2 : (20529424311/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (8812049329/2000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (10186299/100000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (23212817733/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20529424311/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (10186299/100000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (65/128) (33/64) (14147/1024) (1989999/8388608) (20529424311/10000000000) (10186299/100000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (28267/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (28267/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp49 rp50 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9796595676456547339/1024000000000000000) := imul_nn (122340477368665971/12800000000000000) (9796595676456547339/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433733/1048576) (3443451/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1679/512) (4859/1048576) (by norm_num) hx2
  have hc2r : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4949435091/5000000000) := cos_encl2 _ (1679/512) (isub (-12389623/12500000) (-4949435091/5000000000) (imul_py (-4952668733/5000000000) (-2476307779/2500000000) pt48.1 hd2.1 (by norm_num)) (imul_nx (-3180467/5000000000) (3180467/5000000000) pt48.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-663389603/5000000000) := sin_encl2 _ (1679/512) (iadd (-1418594701/10000000000) (-663389603/5000000000) (imul_py (-1372694323/10000000000) (-42896237/312500000) pt48.2 hd2.1 (by norm_num)) (imul_nx (-22950189/5000000000) (22950189/5000000000) pt48.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4949435091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-663389603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6933134021/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6849570653/10000000000) := imul_px (-6933134021/10000000000) (-6849570653/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-992292823/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-229517807/2500000000) := imul_px (-992292823/10000000000) (-229517807/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3066865979/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3150429347/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-992292823/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-229517807/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp52 rp53 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31054473563806594733/2048000000000000000) := imul_nn (193905068949756917/12800000000000000) (31054473563806594733/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2723389/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (663/256) (7741/1048576) (by norm_num) hx3
  have hc3r : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059645249/1250000000) := cos_encl2 _ (663/256) (isub (-534674233/625000000) (-1059645249/1250000000) (imul_py (-2129022723/2500000000) (-2128964707/2500000000) pt51.1 hd3.1 (by norm_num)) (imul_px (-9674209/2500000000) (9674209/2500000000) pt51.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (21218573/40000000) := sin_encl2 _ (663/256) (iadd (5178762153/10000000000) (21218573/40000000) (imul_nn (2620815641/5000000000) (5241774121/10000000000) pt51.2 hd3.1 (by norm_num)) (imul_nx (-62869129/10000000000) (62869129/10000000000) pt51.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1059645249/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (21218573/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4855050037/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-945822637/2000000000) := imul_px (-4855050037/10000000000) (-945822637/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (361131361/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1505257011/5000000000) := imul_nn (361131361/1250000000) (1505257011/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-894092029/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-789341919/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (379351613/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1046221397/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp55 rp56 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1959319135290054413/102400000000000000) := imul_nn (244680954737496087/12800000000000000) (1959319135290054413/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (279069/1048576) (298467/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (141/512) (9699/1048576) (by norm_num) hx4
  have hc4r : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9648342527/10000000000) := cos_encl2 _ (141/512) (isub (9597626831/10000000000) (9648342527/10000000000) (imul_nn (4811389423/5000000000) (601449407/625000000) pt54.1 hd4.1 (by norm_num)) (imul_px (-5030403/2000000000) (5030403/2000000000) pt54.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808240139/10000000000) := sin_encl2 _ (141/512) (iadd (2630100807/10000000000) (2808240139/10000000000) (imul_nn (271911231/1000000000) (679807159/2500000000) pt54.2 hd4.1 (by norm_num)) (imul_px (-89011503/10000000000) (89011503/10000000000) pt54.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9648342527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2808240139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (71802469/156250000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (47208007/100000000) := imul_nn (71802469/156250000) (47208007/100000000) hp4 hc4 (by norm_num)
  have hi4 : (629648091/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1374033103/10000000000) := imul_nn (629648091/5000000000) (1374033103/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1403586979/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1571058431/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3156054247/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3466475897/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp58 rp59 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4549398147079986233/204800000000000000) := imul_nn (568131583088907951/25600000000000000) (4549398147079986233/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3505101/1048576) (3527731/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1717/512) (11315/1048576) (by norm_num) hx5
  have hc5r : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-975301581/1000000000) := cos_encl2 _ (1717/512) (isub (-979897989/1000000000) (-975301581/1000000000) (imul_py (-9776282443/10000000000) (-9775713257/10000000000) pt57.1 hd5.1 (by norm_num)) (imul_nx (-22697447/10000000000) (22697447/10000000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499446443/2500000000) := sin_encl2 _ (1717/512) (iadd (-110444827/500000000) (-499446443/2500000000) (imul_py (-525850597/2500000000) (-525819981/2500000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-13186769/1250000000) (13186769/1250000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-975301581/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-499446443/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-854682107/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-829546883/2000000000) := imul_px (-854682107/2000000000) (-829546883/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-963316779/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-849612567/10000000000) := imul_px (-963316779/10000000000) (-849612567/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1466236577/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1005617553/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (548184367/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (261686333/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp61 rp62 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10129532983338917663/409600000000000000) := imul_nn (632491092637173713/25600000000000000) (10129532983338917663/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6166839/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3005/512) (12599/1048576) (by norm_num) hx6
  have hc6r : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9203350363/10000000000) := cos_encl2 _ (3005/512) (isub (284562823/312500000) (9203350363/10000000000) (imul_nn (366173997/400000000) (4577505387/5000000000) pt60.1 hd6.1 (by norm_num)) (imul_nx (-48339589/10000000000) (48339589/10000000000) pt60.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-782572839/2000000000) := sin_encl2 _ (3005/512) (iadd (-4133155789/10000000000) (-782572839/2000000000) (imul_py (-4023155197/10000000000) (-4022864787/10000000000) pt60.2 hd6.1 (by norm_num)) (imul_px (-6875037/625000000) (6875037/625000000) pt60.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9203350363/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-782572839/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3515079357/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3653523423/10000000000) := imul_nn (3515079357/10000000000) (3653523423/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-820385017/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1510434059/10000000000) := imul_px (-820385017/5000000000) (-1510434059/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (102442139/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (264790587/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (275983717/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1106429271/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp64 rp65 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13751260545842929617/512000000000000000) := imul_nn (686906282616195787/25600000000000000) (13751260545842929617/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1782089/1048576) (1809079/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3507/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-160475667/1250000000) := cos_encl2 _ (3507/2048) (isub (-307748507/2000000000) (-160475667/1250000000) (imul_py (-1411332377/10000000000) (-705607747/5000000000) pt63.1 hd7.1 (by norm_num)) (imul_px (-63705079/5000000000) (63705079/5000000000) pt63.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4959034861/5000000000) := sin_encl2 _ (3507/2048) (iadd (9880922617/10000000000) (4959034861/5000000000) (imul_nn (1237385779/1250000000) (9899906107/10000000000) pt63.2 hd7.1 (by norm_num)) (imul_nx (-3632723/2000000000) (3632723/2000000000) pt63.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-160475667/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4959034861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-564173233/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-228302483/5000000000) := imul_px (-564173233/10000000000) (-228302483/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (140572039/400000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (909104241/2500000000) := imul_nn (140572039/400000000) (909104241/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1484669547/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (273912613/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4066268409/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (948569247/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp67 rp68 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58779574058689110109/2048000000000000000) := imul_nn (734042864212652053/25600000000000000) (58779574058689110109/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3741917/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (455/128) (14557/1048576) (by norm_num) hx8
  have hc8r : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9102214141/10000000000) := cos_encl2 _ (455/128) (isub (-230363981/250000000) (-9102214141/10000000000) (imul_py (-9158827981/10000000000) (-45789727/50000000) pt66.1 hd8.1 (by norm_num)) (imul_nx (-55731259/10000000000) (55731259/10000000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886922091/10000000000) := sin_encl2 _ (455/128) (iadd (-4141606311/10000000000) (-3886922091/10000000000) (imul_py (-2007228813/5000000000) (-501758847/1250000000) pt66.2 hd8.1 (by norm_num)) (imul_nx (-25429737/2000000000) (25429737/2000000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9102214141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886922091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-394211243/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3015645651/10000000000) := imul_px (-394211243/1250000000) (-3015645651/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-708733963/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-25755447/200000000) := imul_px (-708733963/5000000000) (-25755447/200000000) hp8 hs8 (by norm_num)
  have hS8 : (-1669020397/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-824344747/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2648800483/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (691014777/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp70 rp71 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62108947127588116637/2048000000000000000) := imul_nn (193905068949838813/6400000000000000) (62108947127588116637/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2707685/524288) (2723099/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10607/2048) (7707/524288) (by norm_num) hx9
  have hc9r : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (578959077/1250000000) := cos_encl2 _ (10607/2048) (isub (4368643061/10000000000) (578959077/1250000000) (imul_nn (4499914717/10000000000) (14063753/31250000) pt69.1 hd9.1 (by norm_num)) (imul_nx (-16408957/1250000000) (16408957/1250000000) pt69.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215740761/2500000000) := sin_encl2 _ (10607/2048) (iadd (-89962391/100000000) (-2215740761/2500000000) (imul_py (-4465041747/5000000000) (-178582373/200000000) pt69.2 hd9.1 (by norm_num)) (imul_px (-33077803/5000000000) (33077803/5000000000) pt69.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (578959077/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2215740761/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (339895167/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (74589343/500000000) := imul_nn (339895167/2500000000) (74589343/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2897543153/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-275827369/1000000000) := imul_px (-2897543153/10000000000) (-275827369/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (-309439729/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (667442113/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-24874267/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (139360039/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32543586411843956223/1024000000000000000) := imul_nn (81281253782656783/2560000000000000) (32543586411843956223/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350531/1048576) (382653/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (179/512) (16061/1048576) (by norm_num) hx10
  have hc10r : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472376559/500000000) := cos_encl2 _ (179/512) (isub (9341498447/10000000000) (472376559/500000000) (imul_nn (939396377/1000000000) (9395065857/10000000000) pt72.1 hd10.1 (by norm_num)) (imul_px (-52465323/10000000000) (52465323/10000000000) pt72.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3569212267/10000000000) := sin_encl2 _ (179/512) (iadd (656200541/2000000000) (3569212267/10000000000) (imul_nn (3424906583/10000000000) (3425308389/10000000000) pt72.2 hd10.1 (by norm_num)) (imul_px (-71951939/5000000000) (71951939/5000000000) pt72.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (472376559/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3569212267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1374473247/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1440998563/5000000000) := imul_nn (1374473247/5000000000) (1440998563/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (482754503/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (544399341/5000000000) := imul_nn (482754503/5000000000) (544399341/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (487901353/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3549439239/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (5599737/78125000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1785598877/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp76 rp77 h1 h2
  have hx11r : (423228515648747101/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67781305676216767221/2048000000000000000) := imul_nn (423228515648747101/12800000000000000) (67781305676216767221/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1728767/1048576) (1762049/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3409/2048) (16641/1048576) (by norm_num) hx11
  have hc11r : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-194512449/2500000000) := cos_encl2 _ (3409/2048) (isub (-547087817/5000000000) (-194512449/2500000000) (imul_py (-468085831/5000000000) (-117006721/1250000000) pt75.1 hd11.1 (by norm_num)) (imul_px (-39500993/2500000000) (39500993/2500000000) pt75.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2492734957/2500000000) := sin_encl2 _ (3409/2048) (iadd (621248237/625000000) (2492734957/2500000000) (imul_nn (398193157/400000000) (1991216539/2000000000) pt75.2 hd11.1 (by norm_num)) (imul_nx (-14857133/10000000000) (14857133/10000000000) pt75.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-194512449/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2492734957/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-1241307/39062500) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-2720679/125000000) := imul_px (-1241307/39062500) (-2720679/125000000) hp11 hc11 (by norm_num)
  have hi11 : (2780641833/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (579159549/2000000000) := imul_nn (2780641833/10000000000) (579159549/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (2121732173/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3331784919/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3497408169/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2340698311/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp79 rp80 h1 h2
  have hx12r : (877172047374833239/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70240856269582638431/2048000000000000000) := imul_nn (877172047374833239/25600000000000000) (70240856269582638431/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2986469/1048576) (3021339/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5867/2048) (17435/1048576) (by norm_num) hx12
  have hc12r : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299138913/312500000) := cos_encl2 _ (5867/2048) (isub (-9664667671/10000000000) (-299138913/312500000) (imul_py (-1923844259/2000000000) (-1202236449/1250000000) pt78.1 hd12.1 (by norm_num)) (imul_px (-5680797/1250000000) (5680797/1250000000) pt78.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893178279/10000000000) := sin_encl2 _ (5867/2048) (iadd (257291687/1000000000) (2893178279/10000000000) (imul_nn (2732858661/10000000000) (341654561/1250000000) pt78.2 hd12.1 (by norm_num)) (imul_nx (-159941791/10000000000) (159941791/10000000000) pt78.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-299138913/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2893178279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1341851003/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-511372759/2000000000) := imul_px (-1341851003/5000000000) (-511372759/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (687243211/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (40169143/500000000) := imul_nn (687243211/10000000000) (40169143/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-561969833/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (193730281/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (209232569/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2742389741/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp82 rp83 h1 h2
  have hx13r : (905427123183591447/25600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7250342348739050881/204800000000000000) := imul_nn (905427123183591447/25600000000000000) (7250342348739050881/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (259019/65536) (261237/65536) hx13r (by norm_num)
  have hd13 := dtrig _ (8129/2048) (1109/65536) (by norm_num) hx13
  have hc13r : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-265621611/400000000) := cos_encl2 _ (8129/2048) (isub (-3445358019/5000000000) (-265621611/400000000) (imul_py (-6766112533/10000000000) (-338257189/500000000) pt81.1 hd13.1 (by norm_num)) (imul_nx (-24920701/2000000000) (24920701/2000000000) pt81.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7247853777/10000000000) := sin_encl2 _ (8129/2048) (iadd (-7477900323/10000000000) (-7247853777/10000000000) (imul_py (-3681702093/5000000000) (-3681174957/5000000000) pt81.2 hd13.1 (by norm_num)) (imul_nx (-114496137/10000000000) (114496137/10000000000) pt81.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-265621611/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7247853777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1836062831/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-212486241/1250000000) := imul_px (-1836062831/10000000000) (-212486241/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-1992520771/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1855354101/10000000000) := imul_px (-1992520771/10000000000) (-1855354101/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-299754083/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-231242201/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2192130609/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3629425381/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp85 rp86 h1 h2
  have hx14r : (11644840466923187/320000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9324779192032471073/256000000000000000) := imul_nn (11644840466923187/320000000000000) (9324779192032471073/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5215823/1048576) (5252529/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10223/2048) (18353/1048576) (by norm_num) hx14
  have hc14r : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2925171627/10000000000) := cos_encl2 _ (10223/2048) (isub (2588259759/10000000000) (2925171627/10000000000) (imul_nn (689126137/2500000000) (1378463419/5000000000) pt84.1 hd14.1 (by norm_num)) (imul_nx (-168244789/10000000000) (168244789/10000000000) pt84.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9562732017/10000000000) := sin_encl2 _ (10223/2048) (iadd (-9660712189/10000000000) (-9562732017/10000000000) (imul_py (-2403114573/2500000000) (-4805492957/5000000000) pt84.2 hd14.1 (by norm_num)) (imul_px (-48253897/10000000000) (48253897/10000000000) pt84.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2925171627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9562732017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (19905683/312500000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (37510201/500000000) := imul_nn (19905683/312500000) (37510201/500000000) hp14 hc14 (by norm_num)
  have hi14 : (-619408537/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2353429469/10000000000) := imul_px (-619408537/2500000000) (-2353429469/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-220131351/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-10922799/625000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-285503539/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (159499489/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp88 rp89 h1 h2
  have hx15r : (955941720988748663/25600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299017402478833753/8000000000000000) := imul_nn (955941720988748663/25600000000000000) (299017402478833753/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3106649/524288) (3125415/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (3043/512) (9383/524288) (by norm_num) hx15
  have hc15r : (9366963481/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9487780663/10000000000) := cos_encl2 _ (3043/512) (isub (9366963481/10000000000) (9487780663/10000000000) (imul_nn (9426617137/10000000000) (9428127007/10000000000) pt87.1 hd15.1 (by norm_num)) (imul_nx (-7456707/1250000000) (7456707/1250000000) pt87.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-14007847/40000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1581982063/5000000000) := sin_encl2 _ (3043/512) (iadd (-14007847/40000000) (-1581982063/5000000000) (imul_py (-3333229839/10000000000) (-3332696037/10000000000) pt87.2 hd15.1 (by norm_num)) (imul_px (-168731911/10000000000) (168731911/10000000000) pt87.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9366963481/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9487780663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-14007847/40000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1581982063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (555571671/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2348242137/10000000000) := imul_nn (555571671/2500000000) (2348242137/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-173348319/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-187660477/2500000000) := imul_px (-173348319/2000000000) (-187660477/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (115308969/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2173477353/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-576122567/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (131338501/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp91 rp92 h1 h2
  have hx16r : (489361909475155613/12800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19593191352894297123/512000000000000000) := imul_nn (489361909475155613/12800000000000000) (19593191352894297123/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (558139/1048576) (596933/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (141/256) (19397/1048576) (by norm_num) hx16
  have hc16r : (842288913/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4308985593/5000000000) := cos_encl2 _ (141/256) (isub (842288913/1000000000) (4308985593/5000000000) (imul_nn (851970119/1000000000) (4260579563/5000000000) pt90.1 hd16.1 (by norm_num)) (imul_px (-4840603/500000000) (4840603/500000000) pt90.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2537503809/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5391159029/10000000000) := sin_encl2 _ (141/256) (iadd (2537503809/5000000000) (5391159029/10000000000) (imul_nn (1046527121/2000000000) (2616765521/5000000000) pt90.2 hd16.1 (by norm_num)) (imul_px (-157627987/10000000000) (157627987/10000000000) pt90.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (842288913/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4308985593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2537503809/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5391159029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (965477239/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2063150773/10000000000) := imul_nn (965477239/5000000000) (2063150773/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1163449801/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1290648771/10000000000) := imul_nn (1163449801/10000000000) (1290648771/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1196095177/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2118314063/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (11204667/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (72640111/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp94 rp95 h1 h2
  have hx17r : (250031077612878107/6400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80086441596462356637/2048000000000000000) := imul_nn (250031077612878107/6400000000000000) (80086441596462356637/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1434277/1048576) (1473883/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (355/256) (19803/1048576) (by norm_num) hx17
  have hc17r : (1644405803/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2016063219/10000000000) := cos_encl2 _ (355/256) (isub (1644405803/10000000000) (2016063219/10000000000) (imul_nn (18300713/100000000) (915198861/5000000000) pt93.1 hd17.1 (by norm_num)) (imul_px (-185665497/10000000000) (185665497/10000000000) pt93.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4897366851/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9865623273/10000000000) := sin_encl2 _ (355/256) (iadd (4897366851/5000000000) (9865623273/10000000000) (imul_nn (1965860377/2000000000) (983105509/1000000000) pt93.2 hd17.1 (by norm_num)) (imul_px (-34568183/10000000000) (34568183/10000000000) pt93.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1644405803/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (2016063219/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4897366851/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9865623273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (365033491/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (467793467/10000000000) := imul_nn (365033491/10000000000) (467793467/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2174284373/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2289151483/10000000000) := imul_nn (2174284373/10000000000) (2289151483/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (551444769/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4704421593/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (27318613/125000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2052577129/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp97 rp98 h1 h2
  have hx18r : (127537653817126759/3200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4085106924023809751/102400000000000000) := imul_nn (127537653817126759/3200000000000000) (4085106924023809751/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (35325/16384) (35955/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (4455/2048) (315/16384) (by norm_num) hx18
  have hc18r : (-5841669799/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5524239597/10000000000) := cos_encl2 _ (4455/2048) (isub (-5841669799/10000000000) (-5524239597/10000000000) (imul_py (-710434989/1250000000) (-1420607371/2500000000) pt96.1 hd18.1 (by norm_num)) (imul_px (-158189887/10000000000) (158189887/10000000000) pt96.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (162341823/200000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8337153851/10000000000) := sin_encl2 _ (4455/2048) (iadd (162341823/200000000) (8337153851/10000000000) (imul_nn (8226362157/10000000000) (2056970711/2500000000) pt96.2 hd18.1 (by norm_num)) (imul_nx (-109271007/10000000000) (109271007/10000000000) pt96.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-5841669799/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-5524239597/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (162341823/200000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (8337153851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-658047779/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-74351321/625000000) := imul_px (-658047779/5000000000) (-74351321/625000000) hp18 hc18 (by norm_num)
  have hi18 : (1747980519/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (234789271/1250000000) := imul_nn (1747980519/10000000000) (234789271/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (1441128287/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (3514800457/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3933469559/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2991734213/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp100 rp101 h1 h2
  have hx19r : (1039386959645421147/25600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10403807078015385839/256000000000000000) := imul_nn (1039386959645421147/25600000000000000) (10403807078015385839/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3042901/1048576) (3083691/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (5983/2048) (20395/1048576) (by norm_num) hx19
  have hc19r : (-2450252509/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4857096921/5000000000) := cos_encl2 _ (5983/2048) (isub (-2450252509/2500000000) (-4857096921/5000000000) (imul_py (-2439631219/2500000000) (-4878339501/5000000000) pt99.1 hd19.1 (by norm_num)) (imul_px (-1062129/250000000) (1062129/250000000) pt99.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (1994087583/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2374111039/10000000000) := sin_encl2 _ (5983/2048) (iadd (1994087583/10000000000) (2374111039/10000000000) (imul_nn (545973181/2500000000) (1092152949/5000000000) pt99.2 hd19.1 (by norm_num)) (imul_nx (-189805141/10000000000) (189805141/10000000000) pt99.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2450252509/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4857096921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (1994087583/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (2374111039/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-429480841/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-203267801/1000000000) := imul_px (-429480841/2000000000) (-203267801/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (208629663/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (520168433/10000000000) := imul_nn (208629663/5000000000) (520168433/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-353137959/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1482122447/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (870145777/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (6503636859/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp103 rp104 h1 h2
  have hx20r : (1057493492564226297/25600000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (84680364176575990829/2048000000000000000) := imul_nn (1057493492564226297/25600000000000000) (84680364176575990829/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (3784397/1048576) (3825971/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (929/256) (20787/1048576) (by norm_num) hx20
  have hc20r : (-8928766427/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1092672079/1250000000) := cos_encl2 _ (929/256) (isub (-8928766427/10000000000) (-1092672079/1250000000) (imul_py (-2208984911/2500000000) (-1766840683/2000000000) pt102.1 hd20.1 (by norm_num)) (imul_nx (-92826783/10000000000) (92826783/10000000000) pt102.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-4857702823/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4506454889/10000000000) := sin_encl2 _ (929/256) (iadd (-4857702823/10000000000) (-4506454889/10000000000) (imul_py (-4682538907/10000000000) (-936323761/2000000000) pt102.2 hd20.1 (by norm_num)) (imul_nx (-43790979/2500000000) (43790979/2500000000) pt102.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-8928766427/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1092672079/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-4857702823/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-4506454889/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1905233299/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1779947911/10000000000) := imul_px (-1905233299/10000000000) (-1779947911/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-518271883/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-114702399/1250000000) := imul_px (-518271883/5000000000) (-114702399/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-2611509217/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-37228183/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (3314185119/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (5586017667/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp106 rp107 h1 h2
  have hx21r : (1074716420516035793/25600000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (537871973419708459/12800000000000000) := imul_nn (1074716420516035793/25600000000000000) (537871973419708459/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1122499/262144) (1133117/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (8811/2048) (5309/262144) (by norm_num) hx21
  have hc21r : (-834625909/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3800860097/10000000000) := cos_encl2 _ (8811/2048) (isub (-834625909/2000000000) (-3800860097/10000000000) (imul_py (-3987403683/10000000000) (-3986585959/10000000000) pt105.1 hd21.1 (by norm_num)) (imul_nx (-92862931/5000000000) (92862931/5000000000) pt105.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-72276503/78125000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1817600817/2000000000) := sin_encl2 _ (8811/2048) (iadd (-72276503/78125000) (-1817600817/2000000000) (imul_py (-573164911/625000000) (-9168757893/10000000000) pt105.2 hd21.1 (by norm_num)) (imul_nx (-5047113/625000000) (5047113/625000000) pt105.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-834625909/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-3800860097/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-72276503/78125000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1817600817/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-434173007/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-150828203/2000000000) := imul_px (-434173007/5000000000) (-150828203/2000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1925032427/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-450795113/2500000000) := imul_px (-1925032427/10000000000) (-450795113/2500000000) hp21 hs21 (by norm_num)
  have hS21 : (-3479855231/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1051966479/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (347288173/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (756567443/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp109 rp110 h1 h2
  have hx22r : (1091137986035152669/25600000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (87374497029104873871/2048000000000000000) := imul_nn (1091137986035152669/25600000000000000) (87374497029104873871/2048000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5162623/1048576) (5205377/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (10125/2048) (21377/1048576) (by norm_num) hx22
  have hc22r : (2095068331/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2492405843/10000000000) := cos_encl2 _ (10125/2048) (isub (2095068331/10000000000) (2492405843/10000000000) (imul_nn (573374683/2500000000) (1146987721/5000000000) pt108.1 hd22.1 (by norm_num)) (imul_nx (-198430401/10000000000) (198430401/10000000000) pt108.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-7640699/7812500) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1210567361/1250000000) := sin_encl2 _ (10125/2048) (iadd (-7640699/7812500) (-1210567361/1250000000) (imul_py (-486666407/500000000) (-2432826367/2500000000) pt108.2 hd22.1 (by norm_num)) (imul_px (-2338329/500000000) (2338329/500000000) pt108.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (2095068331/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (2492405843/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-7640699/7812500) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1210567361/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (202770957/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (50632847/1000000000) := imul_nn (202770957/5000000000) (50632847/1000000000) hp22 hc22 (by norm_num)
  have hi22 : (-993405709/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-234329257/1250000000) := imul_px (-993405709/5000000000) (-234329257/1250000000) hp22 hs22 (by norm_num)
  have hS22 : (-3074313317/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-545638009/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-298829363/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (1908203159/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (31970977/1250000000) (1489120513/10000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-8249032817/10000000000) (13168744799/5000000000) hT hI22 (by norm_num)
  have e3 := icmul (2230480527/2500000000) (556961317/500000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (928657107/10000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (38965836451/10000000000) := iadd (928657107/10000000000) (38965836451/10000000000) (iadd (-7993265001/10000000000) (27826610111/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-42432428971/10000000000) (-117559947/156250000) hT hS22 (by norm_num)
  have f2 := imul_nx (-462142953/5000000000) (144745473/5000000000) hM hI22 (by norm_num)
  have f3 := icmul (-10927462799/2500000000) (-2577621827/625000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (-295994137/2000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (18555150247/5000000000) := isub (-295994137/2000000000) (18555150247/5000000000) (isub (-42721919917/10000000000) (-3299775351/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-245252853/10000000000) (-47524443/2500000000) hM hr22 (by norm_num)
  have u2 := imul_px (-13711230067/5000000000) (-12924723081/5000000000) hT hi22 (by norm_num)
  have hY := iadd (-27667712987/10000000000) (-13019771967/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2796021399/5000000000) (1747117537/2500000000) hT hr22 (by norm_num)
  have v2 := imul_nx (878734713/10000000000) (962361781/10000000000) hM hi22 (by norm_num)
  have hYI := isub (4629681017/10000000000) (1221947087/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-643310547/2500000000) (-2416992187/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1907593214513/10000000000) (-475949859619/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (4309082031/10000000000) (8626403809/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-96586875369/10000000000) (-15441409363/2000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-1713903759/10000000000) (-100974399/1250000000) hwi hi22 (by norm_num)
  have hZ := iadd (-12287597391/1250000000) (-78014842007/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (174751337/10000000000) (87355877/2000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (89223181579/2500000000) (7580055959/200000000) hw hi22 (by norm_num)
  have hZI := isub (-378828046613/10000000000) (-356455946931/10000000000) g3 g4 (by norm_num)
  have hPR2 : (13576077637/10000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (2625209109/500000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-2984896563/5000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (16722624033/5000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (13576077637/10000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 22 σ t (33/64) (17/32) (28267/2048) (1704133/8388608) (13576077637/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (28267/2048) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28267/2048) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp111 rp112 h1 h2
  have hx2r : (9796595676430824369/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (9796595676430824369/1024000000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3443315/1048576) (3453325/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6735/2048) (5005/1048576) (by norm_num) hx2
  have hc2r : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885073331/10000000000) := cos_encl2 _ (6735/2048) (isub (-395966673/400000000) (-9885073331/10000000000) (imul_py (-4946088211/5000000000) (-4946031867/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-6990403/10000000000) (6990403/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354323931/2500000000) := sin_encl2 _ (6735/2048) (iadd (-302349179/2000000000) (-354323931/2500000000) (imul_py (-5720817/39062500) (-1464512467/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-47216743/10000000000) (47216743/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885073331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-354323931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6924368309/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6877164433/10000000000) := imul_px (-6924368309/10000000000) (-6877164433/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1057451153/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-197205937/2000000000) := imul_px (-1057451153/10000000000) (-197205937/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3075631691/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3122835567/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1057451153/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-197205937/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp113 rp114 h1 h2
  have hx3r : (15527236781877560263/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (15527236781877560263/1024000000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1361353/524288) (1369143/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5333/2048) (3895/524288) (by norm_num) hx3
  have hc3r : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8551179911/10000000000) := cos_encl2 _ (5333/2048) (isub (-345100041/400000000) (-8551179911/10000000000) (imul_py (-4294729493/5000000000) (-171784439/200000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-38042039/10000000000) (38042039/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2592237807/5000000000) := sin_encl2 _ (5333/2048) (iadd (5056710009/10000000000) (2592237807/5000000000) (imul_nn (1280130539/2500000000) (5120663467/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-63812147/10000000000) (63812147/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8551179911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2592237807/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4896316601/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-962305093/2000000000) := imul_px (-4896316601/10000000000) (-962305093/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2845278573/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1471157983/5000000000) := imul_nn (2845278573/10000000000) (1471157983/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-182068491/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-844344949/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (89391371/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1956286281/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp115 rp116 h1 h2
  have hx4r : (19593191352874792893/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (19593191352874792893/1024000000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (298019/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (601/2048) (9693/1048576) (by norm_num) hx4
  have hc4r : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799617723/5000000000) := cos_encl2 _ (601/2048) (isub (9545347677/10000000000) (4799617723/5000000000) (imul_nn (4786043533/5000000000) (9572496057/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-26739389/10000000000) (26739389/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981119709/10000000000) := sin_encl2 _ (601/2048) (iadd (2804020479/10000000000) (2981119709/10000000000) (imul_nn (2892508299/10000000000) (2892631889/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-4424391/500000000) (4424391/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4799617723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981119709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (924018837/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1174193321/2500000000) := imul_nn (924018837/2000000000) (1174193321/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (678594387/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (91163793/625000000) := imul_nn (678594387/5000000000) (91163793/625000000) hp4 hs4 (by norm_num)
  have hS4 : (111976371/400000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1504041693/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1572508097/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3414906969/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp117 rp118 h1 h2
  have hx5r : (45493981470748331589/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (45493981470748331589/2048000000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (881931/262144) (887541/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (27/8) (2805/262144) (by norm_num) hx5
  have hc5r : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703533547/10000000000) := cos_encl2 _ (27/8) (isub (-9753588421/10000000000) (-9703533547/10000000000) (imul_py (-486441973/500000000) (-2432070627/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-24748961/10000000000) (24748961/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104352467/5000000000) := sin_encl2 _ (27/8) (iadd (-483407781/2000000000) (-1104352467/5000000000) (imul_py (-3700701/16000000) (-1156402857/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5205039/500000000) (5205039/500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703533547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1104352467/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2126807483/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4178906497/10000000000) := imul_px (-2126807483/5000000000) (-4178906497/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-527044633/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-475598469/5000000000) := imul_px (-527044633/5000000000) (-475598469/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1454205691/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1170823111/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (130682933/625000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2463710031/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp119 rp120 h1 h2
  have hx6r : (50647664916643029307/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (50647664916643029307/2048000000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3083205/524288) (3095611/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3017/512) (6203/524288) (by norm_num) hx6
  have hc6r : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9291828063/10000000000) := cos_encl2 _ (3017/512) (isub (9201085673/10000000000) (9291828063/10000000000) (imul_nn (4623066639/5000000000) (4623390229/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-9009521/2000000000) (9009521/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739566313/2000000000) := sin_encl2 _ (3017/512) (iadd (-489612577/1250000000) (-739566313/2000000000) (imul_py (-1903749667/5000000000) (-3807232847/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-54700641/5000000000) (54700641/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9291828063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-739566313/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3601847687/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3688647083/10000000000) := imul_nn (3601847687/10000000000) (3688647083/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-777460793/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-723774701/5000000000) := imul_px (-777460793/5000000000) (-723774701/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (536910499/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (629455993/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (268002671/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1016160629/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp121 rp122 h1 h2
  have hx7r : (55005042183320131193/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (55005042183320131193/2048000000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1808517/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3559/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-766661213/5000000000) := cos_encl2 _ (3559/2048) (isub (-895483209/5000000000) (-766661213/5000000000) (imul_py (-831107633/5000000000) (-831036789/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-8046947/625000000) (8046947/625000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9882587501/10000000000) := sin_encl2 _ (3559/2048) (iadd (9838340687/10000000000) (9882587501/10000000000) (imul_nn (394401753/400000000) (9860884363/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-10851569/5000000000) (10851569/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-766661213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9882587501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-656650019/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-553703501/10000000000) := imul_px (-656650019/10000000000) (-553703501/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1776379057/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1811703781/5000000000) := imul_nn (1776379057/5000000000) (1811703781/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1490991977/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1964120471/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (63886929/156250000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4639568191/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp123 rp124 h1 h2
  have hx8r : (58779574058637494567/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (58779574058637494567/2048000000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3741549/1048576) (3770515/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (917/256) (14483/1048576) (by norm_num) hx8
  have hc8r : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2246474733/2500000000) := cos_encl2 _ (917/256) (isub (-9104533447/10000000000) (-2246474733/2500000000) (imul_py (-9045647607/10000000000) (-2261196193/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-736073/125000000) (736073/125000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4138016707/10000000000) := sin_encl2 _ (917/256) (iadd (-1097075381/2500000000) (-4138016707/10000000000) (imul_py (-85267249/200000000) (-4262955781/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-62469537/5000000000) (62469537/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2246474733/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4138016707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-779008383/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1512934723/5000000000) := imul_px (-779008383/2500000000) (-1512934723/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1501899551/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1393416331/10000000000) := imul_px (-1501899551/10000000000) (-1393416331/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-325008311/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-42469959/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (517372781/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (162307593/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp125 rp126 h1 h2
  have hx9r : (15527236781884118207/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (15527236781884118207/512000000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1361547/262144) (1369205/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10667/2048) (3829/262144) (by norm_num) hx9
  have hc9r : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1222127843/2500000000) := cos_encl2 _ (10667/2048) (isub (578886569/1250000000) (1222127843/2500000000) (imul_nn (4759548073/10000000000) (4760055851/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-128455521/10000000000) (128455521/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-545247299/625000000) := sin_encl2 _ (10667/2048) (iadd (-8863950209/10000000000) (-545247299/625000000) (imul_py (-1099302821/1250000000) (-351739377/400000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-69527641/10000000000) (69527641/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1222127843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-545247299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1466212573/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (157451047/1000000000) := imul_nn (1466212573/10000000000) (157451047/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1115209/3906250) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-690505263/2500000000) := imul_px (-1115209/3906250) (-690505263/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-79414491/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (102552299/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-53614227/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (60516351/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp127 rp128 h1 h2
  have hx10r : (6508717282363624037/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (6508717282363624037/204800000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (95547/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (389/1024) (4037/262144) (by norm_num) hx10
  have hc10r : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344185709/10000000000) := cos_encl2 _ (389/1024) (isub (9228874967/10000000000) (9344185709/10000000000) (imul_nn (9285979711/10000000000) (1857416193/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-7138093/1250000000) (7138093/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925568407/5000000000) := sin_encl2 _ (389/1024) (iadd (178232813/500000000) (1925568407/5000000000) (imul_nn (926919171/2500000000) (370811639/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-17877553/1250000000) (17877553/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9344185709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925568407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2765101357/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1425235643/5000000000) := imul_nn (2765101357/10000000000) (1425235643/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1068021389/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1174800593/10000000000) := imul_nn (1068021389/10000000000) (1174800593/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (20850179/80000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3363232781/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (399975127/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1658931401/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp129 rp130 h1 h2
  have hx11r : (33890652838082533439/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33923024424291173661/1024000000000000000) := imul_nn (33890652838082533439/1024000000000000000) (33923024424291173661/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (881019/524288) (897669/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1737/1024) (8325/524288) (by norm_num) hx11
  have hc11r : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093940211/10000000000) := cos_encl2 _ (1737/1024) (isub (-352293547/2500000000) (-1093940211/10000000000) (imul_py (-250327219/2000000000) (-39108697/312500000) pt27.1 hd11.1 (by norm_num)) (imul_px (-157538093/10000000000) (157538093/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9941235477/10000000000) := sin_encl2 _ (1737/1024) (iadd (396009443/400000000) (9941235477/10000000000) (imul_nn (9920110401/10000000000) (9921361151/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-9937163/5000000000) (9937163/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1093940211/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9941235477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-204628827/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-311809503/10000000000) := imul_px (-204628827/5000000000) (-311809503/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2821897997/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (180448181/625000000) := imul_nn (2821897997/10000000000) (180448181/625000000) hp11 hs11 (by norm_num)
  have hS11 : (2197014721/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1525711639/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3621848251/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4546102297/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp131 rp132 h1 h2
  have hx12r : (70240856269530909821/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35153974374563469271/1024000000000000000) := imul_nn (70240856269530909821/2048000000000000000) (35153974374563469271/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (188833/65536) (191007/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (5935/2048) (1087/65536) (by norm_num) hx12
  have hc12r : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9663307047/10000000000) := cos_encl2 _ (5935/2048) (isub (-2436166891/2500000000) (-9663307047/10000000000) (imul_py (-9704654757/10000000000) (-4851659927/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-40012807/10000000000) (40012807/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (643341207/2500000000) := sin_encl2 _ (5935/2048) (iadd (225110429/1000000000) (643341207/2500000000) (imul_nn (1206034321/5000000000) (603100119/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-628767/39062500) (628767/39062500) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9663307047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (643341207/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1352958259/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2631731533/10000000000) := imul_px (-1352958259/5000000000) (-2631731533/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (613071913/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (142915299/2000000000) := imul_nn (613071913/10000000000) (142915299/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-508901797/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (83938349/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1058730041/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (657584849/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp133 rp134 h1 h2
  have hx13r : (72503423487338751933/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3628633856002099721/102400000000000000) := imul_nn (72503423487338751933/2048000000000000000) (3628633856002099721/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4179521/1048576) (4215231/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4099/1024) (17855/1048576) (by norm_num) hx13
  have hc13r : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399006193/625000000) := cos_encl2 _ (4099/1024) (isub (-3321714499/5000000000) (-399006193/625000000) (imul_py (-6514236241/10000000000) (-1302658369/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-129192757/10000000000) (129192757/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3737559377/5000000000) := sin_encl2 _ (4099/1024) (iadd (-7698065633/10000000000) (-3737559377/5000000000) (imul_py (-7587142163/10000000000) (-474127639/625000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11092347/1000000000) (11092347/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-399006193/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3737559377/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1770172067/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-166732279/1000000000) := imul_px (-1770172067/10000000000) (-166732279/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1025592413/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1952262283/10000000000) := imul_px (-1025592413/5000000000) (-1952262283/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-284884233/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-249526209/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1091867669/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3308416509/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp135 rp136 h1 h2
  have hx14r : (932477919202599793/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4666843005259962793/128000000000000000) := imul_nn (932477919202599793/25600000000000000) (4666843005259962793/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5252257/1048576) (5288799/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5147/1024) (18271/1048576) (by norm_num) hx14
  have hc14r : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325417531/1000000000) := cos_encl2 _ (5147/1024) (isub (2922251691/10000000000) (325417531/1000000000) (imul_nn (1543989537/5000000000) (3088447927/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-165727383/10000000000) (165727383/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4727932861/5000000000) := sin_encl2 _ (5147/1024) (iadd (-9564939427/10000000000) (-4727932861/5000000000) (imul_py (-2377781127/2500000000) (-9509680641/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-53814919/10000000000) (53814919/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (325417531/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4727932861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (734160431/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (166916387/2000000000) := imul_nn (734160431/10000000000) (166916387/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2453071791/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-296950913/1250000000) := imul_px (-2453071791/10000000000) (-296950913/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-1544913433/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-41304911/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-269336453/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (186561841/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp137 rp138 h1 h2
  have hx15r : (76548455034529627357/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149651508574240673/4000000000000000) := imul_nn (76548455034529627357/2048000000000000000) (149651508574240673/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3125307/524288) (3144133/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12245/2048) (9413/524288) (by norm_num) hx15
  have hc15r : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9594698577/10000000000) := cos_encl2 _ (12245/2048) (isub (9485612757/10000000000) (9594698577/10000000000) (imul_nn (9539386807/10000000000) (9540924527/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-1075481/200000000) (1075481/200000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705835823/2500000000) := sin_encl2 _ (12245/2048) (iadd (-316641911/1000000000) (-705835823/2500000000) (imul_py (-599024513/2000000000) (-2994639837/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-34259309/2000000000) (34259309/2000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9594698577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-705835823/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (287319353/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1187352253/5000000000) := imul_nn (287319353/1250000000) (1187352253/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-783694211/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-342076443/5000000000) := imul_px (-783694211/10000000000) (-342076443/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (753641391/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (490413849/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-131628833/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (248656319/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp139 rp140 h1 h2
  have hx16r : (39186382705762673407/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9805953163384710843/256000000000000000) := imul_nn (39186382705762673407/1024000000000000000) (9805953163384710843/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (596039/1048576) (634809/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (601/1024) (19385/1048576) (by norm_num) hx16
  have hc16r : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8428915947/10000000000) := cos_encl2 _ (601/1024) (isub (4111366741/5000000000) (8428915947/10000000000) (imul_nn (8325113277/10000000000) (1040817019/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-20475959/2000000000) (20475959/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5691873949/10000000000) := sin_encl2 _ (601/1024) (iadd (5383062641/10000000000) (5691873949/10000000000) (imul_nn (5536995121/10000000000) (5537941469/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-481039/31250000) (481039/31250000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8428915947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5691873949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (963173221/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2017890763/10000000000) := imul_nn (963173221/5000000000) (2017890763/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1261094451/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (681320109/5000000000) := imul_nn (1261094451/10000000000) (681320109/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2679987833/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3979546159/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (208063787/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1611296537/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp141 rp142 h1 h2
  have hx17r : (20021610399102621673/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40081469178375949317/1024000000000000000) := imul_nn (20021610399102621673/512000000000000000) (40081469178375949317/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1473869/1048576) (1513139/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (2917/2048) (19635/1048576) (by norm_num) hx17
  have hc17r : (1274062071/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (822407629/5000000000) := cos_encl2 _ (2917/2048) (isub (1274062071/10000000000) (822407629/5000000000) (imul_nn (729655359/5000000000) (1459566611/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-185248647/10000000000) (185248647/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (493192223/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9920240813/10000000000) := sin_encl2 _ (2917/2048) (iadd (493192223/500000000) (9920240813/10000000000) (imul_nn (4945587711/5000000000) (9892909851/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-13665481/5000000000) (13665481/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1274062071/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (822407629/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (493192223/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9920240813/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (144576313/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (381651639/10000000000) := imul_nn (144576313/5000000000) (381651639/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2238632323/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2301824561/10000000000) := imul_nn (2238632323/10000000000) (2301824561/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2969140459/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2180598899/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (244669611/1000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1956560549/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-132028449/625000000) (-1414980999/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (16884950913/5000000000) (54061449389/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (2457797321/5000000000) (6488077863/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (9143260321/2500000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (59134546253/10000000000) := iadd (9143260321/2500000000) (59134546253/10000000000) (iadd (15828723321/5000000000) (5264646839/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20490403651/5000000000) (15062955383/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-118463627/625000000) (-583001807/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (38056749491/10000000000) (39131017537/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (3015793379/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (24090490073/10000000000) := isub (3015793379/10000000000) (24090490073/10000000000) (isub (10536702729/2500000000) (15536809891/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-184862513/10000000000) (-68899649/5000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (6179630847/2000000000) (1987543461/625000000) hT hi17 (by norm_num)
  have hY := iadd (15356645861/5000000000) (15831448039/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1995477851/5000000000) (659085173/1250000000) hT hr17 (by norm_num)
  have v2 := imul_py (-34842071/312500000) (-133356027/1250000000) hM hi17 (by norm_num)
  have hYI := isub (2528901959/5000000000) (798453457/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-955598187447/5000000000) (-953738623857/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (269575119/625000000) (6475982667/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-72941122893/10000000000) (-55155205521/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (965567319/10000000000) (372664399/2500000000) hwi hi17 (by norm_num)
  have hZ := iadd (-35987777787/5000000000) (-2146581917/400000000) g1 g2 (by norm_num)
  have g3 := imul_nn (24943473/2000000000) (12357847/500000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-439923875663/10000000000) (-427014022211/10000000000) hw hi17 (by norm_num)
  have hZI := isub (53392342447/1250000000) (440171032603/10000000000) g3 g4 (by norm_num)
  have hPR2 : (10194385947/5000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (43514838883/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1915796901/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (4743857851/2000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (10194385947/5000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1915796901/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (33/64) (67/128) (14147/1024) (1946435/8388608) (10194385947/5000000000) (1915796901/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (28267/2048) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28267/2048) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp143 rp144 h1 h2
  have hx2r : (9796595676430824369/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (9796595676430824369/1024000000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3443315/1048576) (3453325/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6735/2048) (5005/1048576) (by norm_num) hx2
  have hc2r : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885073331/10000000000) := cos_encl2 _ (6735/2048) (isub (-395966673/400000000) (-9885073331/10000000000) (imul_py (-4946088211/5000000000) (-4946031867/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-6990403/10000000000) (6990403/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354323931/2500000000) := sin_encl2 _ (6735/2048) (iadd (-302349179/2000000000) (-354323931/2500000000) (imul_py (-5720817/39062500) (-1464512467/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-47216743/10000000000) (47216743/10000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885073331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-354323931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6886972397/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-427501491/625000000) := imul_px (-6886972397/10000000000) (-427501491/625000000) hp2 hc2 (by norm_num)
  have hi2 : (-32866883/312500000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-980704567/10000000000) := imul_px (-32866883/312500000) (-980704567/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3113027603/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (197498509/625000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-32866883/312500000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-980704567/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp145 rp146 h1 h2
  have hx3r : (15527236781877560263/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (15527236781877560263/1024000000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1361353/524288) (1369143/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5333/2048) (3895/524288) (by norm_num) hx3
  have hc3r : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8551179911/10000000000) := cos_encl2 _ (5333/2048) (isub (-345100041/400000000) (-8551179911/10000000000) (imul_py (-4294729493/5000000000) (-171784439/200000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-38042039/10000000000) (38042039/10000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2592237807/5000000000) := sin_encl2 _ (5333/2048) (iadd (5056710009/10000000000) (2592237807/5000000000) (imul_nn (1280130539/2500000000) (5120663467/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-63812147/10000000000) (63812147/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8551179911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2592237807/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2427235967/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2385202601/5000000000) := imul_px (-2427235967/5000000000) (-2385202601/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2820962251/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1458585243/5000000000) := imul_nn (2820962251/10000000000) (1458585243/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1741444331/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-805214529/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (353844399/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1936465919/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp147 rp148 h1 h2
  have hx4r : (19593191352874792893/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (19593191352874792893/1024000000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (298019/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (601/2048) (9693/1048576) (by norm_num) hx4
  have hc4r : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799617723/5000000000) := cos_encl2 _ (601/2048) (isub (9545347677/10000000000) (4799617723/5000000000) (imul_nn (4786043533/5000000000) (9572496057/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-26739389/10000000000) (26739389/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981119709/10000000000) := sin_encl2 _ (601/2048) (iadd (2804020479/10000000000) (2981119709/10000000000) (imul_nn (2892508299/10000000000) (2892631889/10000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-4424391/500000000) (4424391/500000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4799617723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981119709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4570326679/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4646179551/10000000000) := imul_nn (4570326679/10000000000) (4646179551/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (67128459/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1442908397/10000000000) := imul_nn (67128459/500000000) (1442908397/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (707220587/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3035750493/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (124471647/400000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (844843579/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp149 rp150 h1 h2
  have hx5r : (45493981470748331589/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (45493981470748331589/2048000000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (881931/262144) (887541/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (27/8) (2805/262144) (by norm_num) hx5
  have hc5r : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703533547/10000000000) := cos_encl2 _ (27/8) (isub (-9753588421/10000000000) (-9703533547/10000000000) (imul_py (-486441973/500000000) (-2432070627/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-24748961/10000000000) (24748961/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104352467/5000000000) := sin_encl2 _ (27/8) (iadd (-483407781/2000000000) (-1104352467/5000000000) (imul_py (-3700701/16000000) (-1156402857/5000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-5205039/500000000) (5205039/500000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703533547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1104352467/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4200465947/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4126690741/10000000000) := imul_px (-4200465947/10000000000) (-4126690741/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-260229599/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-939311659/10000000000) := imul_px (-260229599/2500000000) (-939311659/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1371583599/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-136367531/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (2070872779/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2440062657/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp151 rp152 h1 h2
  have hx6r : (50647664916643029307/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (50647664916643029307/2048000000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3083205/524288) (3095611/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3017/512) (6203/524288) (by norm_num) hx6
  have hc6r : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9291828063/10000000000) := cos_encl2 _ (3017/512) (isub (9201085673/10000000000) (9291828063/10000000000) (imul_nn (4623066639/5000000000) (4623390229/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-9009521/2000000000) (9009521/2000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739566313/2000000000) := sin_encl2 _ (3017/512) (iadd (-489612577/1250000000) (-739566313/2000000000) (imul_py (-1903749667/5000000000) (-3807232847/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-54700641/5000000000) (54700641/5000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9291828063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-739566313/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3551780101/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1818686191/5000000000) := imul_nn (3551780101/10000000000) (1818686191/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-19166339/125000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1427427701/10000000000) := imul_px (-19166339/125000000) (-1427427701/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1090098251/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1273216067/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (537565659/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (253158739/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp153 rp154 h1 h2
  have hx7r : (55005042183320131193/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (55005042183320131193/2048000000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1808517/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3559/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-766661213/5000000000) := cos_encl2 _ (3559/2048) (isub (-895483209/5000000000) (-766661213/5000000000) (imul_py (-831107633/5000000000) (-831036789/5000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-8046947/625000000) (8046947/625000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9882587501/10000000000) := sin_encl2 _ (3559/2048) (iadd (9838340687/10000000000) (9882587501/10000000000) (imul_nn (394401753/400000000) (9860884363/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-10851569/5000000000) (10851569/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-766661213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9882587501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-161685693/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-545349529/10000000000) := imul_px (-161685693/2500000000) (-545349529/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1749578031/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (223046199/625000000) := imul_nn (1749578031/5000000000) (223046199/625000000) hp7 hs7 (by norm_num)
  have hS7 : (153345373/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (400216521/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4036721721/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (229068707/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp155 rp156 h1 h2
  have hx8r : (58779574058637494567/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (58779574058637494567/2048000000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3741549/1048576) (3770515/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (917/256) (14483/1048576) (by norm_num) hx8
  have hc8r : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2246474733/2500000000) := cos_encl2 _ (917/256) (isub (-9104533447/10000000000) (-2246474733/2500000000) (imul_py (-9045647607/10000000000) (-2261196193/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-736073/125000000) (736073/125000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4138016707/10000000000) := sin_encl2 _ (917/256) (iadd (-1097075381/2500000000) (-4138016707/10000000000) (imul_py (-85267249/200000000) (-4262955781/10000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-62469537/5000000000) (62469537/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2246474733/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4138016707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-306582059/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2977109373/10000000000) := imul_px (-306582059/1000000000) (-2977109373/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-738848687/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-685481131/5000000000) := imul_px (-738848687/5000000000) (-685481131/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-76618343/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-61001673/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2559024347/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1605205939/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp157 rp158 h1 h2
  have hx9r : (15527236781884118207/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (15527236781884118207/512000000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1361547/262144) (1369205/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10667/2048) (3829/262144) (by norm_num) hx9
  have hc9r : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1222127843/2500000000) := cos_encl2 _ (10667/2048) (isub (578886569/1250000000) (1222127843/2500000000) (imul_nn (4759548073/10000000000) (4760055851/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-128455521/10000000000) (128455521/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-545247299/625000000) := sin_encl2 _ (10667/2048) (iadd (-8863950209/10000000000) (-545247299/625000000) (imul_py (-1099302821/1250000000) (-351739377/400000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-69527641/10000000000) (69527641/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1222127843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-545247299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1441258491/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1547713311/10000000000) := imul_nn (1441258491/10000000000) (1547713311/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-701586469/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1357506533/5000000000) := imul_px (-701586469/2500000000) (-1357506533/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-91108369/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (571686543/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-247321529/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (123849703/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp159 rp160 h1 h2
  have hx10r : (6508717282363624037/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (6508717282363624037/204800000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (95547/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (389/1024) (4037/262144) (by norm_num) hx10
  have hc10r : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344185709/10000000000) := cos_encl2 _ (389/1024) (isub (9228874967/10000000000) (9344185709/10000000000) (imul_nn (9285979711/10000000000) (1857416193/2000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-7138093/1250000000) (7138093/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925568407/5000000000) := sin_encl2 _ (389/1024) (iadd (178232813/500000000) (1925568407/5000000000) (imul_nn (926919171/2500000000) (370811639/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-17877553/1250000000) (17877553/1250000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9344185709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925568407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (169737781/625000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2799652871/10000000000) := imul_nn (169737781/625000000) (2799652871/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (524490229/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (7211601/62500000) := imul_nn (524490229/5000000000) (7211601/62500000) hp10 hs10 (by norm_num)
  have hS10 : (2624696127/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1685669707/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (801658929/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (412313743/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp161 rp162 h1 h2
  have hx11r : (33890652838082533439/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33923024424291173661/1024000000000000000) := imul_nn (33890652838082533439/1024000000000000000) (33923024424291173661/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (881019/524288) (897669/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1737/1024) (8325/524288) (by norm_num) hx11
  have hc11r : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093940211/10000000000) := cos_encl2 _ (1737/1024) (isub (-352293547/2500000000) (-1093940211/10000000000) (imul_py (-250327219/2000000000) (-39108697/312500000) pt27.1 hd11.1 (by norm_num)) (imul_px (-157538093/10000000000) (157538093/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9941235477/10000000000) := sin_encl2 _ (1737/1024) (iadd (396009443/400000000) (9941235477/10000000000) (imul_nn (9920110401/10000000000) (9921361151/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-9937163/5000000000) (9937163/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1093940211/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9941235477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-401662137/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-30602259/1000000000) := imul_px (-401662137/10000000000) (-30602259/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (2769526027/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2833587159/10000000000) := imul_nn (2769526027/10000000000) (2833587159/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (222303399/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (383164603/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (892796239/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4482842131/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp163 rp164 h1 h2
  have hx12r : (70240856269530909821/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35153974374563469271/1024000000000000000) := imul_nn (70240856269530909821/2048000000000000000) (35153974374563469271/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (188833/65536) (191007/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (5935/2048) (1087/65536) (by norm_num) hx12
  have hc12r : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9663307047/10000000000) := cos_encl2 _ (5935/2048) (isub (-2436166891/2500000000) (-9663307047/10000000000) (imul_py (-9704654757/10000000000) (-4851659927/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-40012807/10000000000) (40012807/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (643341207/2500000000) := sin_encl2 _ (5935/2048) (iadd (225110429/1000000000) (643341207/2500000000) (imul_nn (1206034321/5000000000) (603100119/2500000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-628767/39062500) (628767/39062500) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9663307047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (643341207/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-82934137/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-516226719/2000000000) := imul_px (-82934137/312500000) (-516226719/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (60128493/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (350419/5000000) := imul_nn (60128493/1000000000) (350419/5000000) hp12 hs12 (by norm_num)
  have hS12 : (-215429197/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (484183229/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2086234943/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5183680131/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp165 rp166 h1 h2
  have hx13r : (72503423487338751933/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3628633856002099721/102400000000000000) := imul_nn (72503423487338751933/2048000000000000000) (3628633856002099721/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4179521/1048576) (4215231/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4099/1024) (17855/1048576) (by norm_num) hx13
  have hc13r : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399006193/625000000) := cos_encl2 _ (4099/1024) (isub (-3321714499/5000000000) (-399006193/625000000) (imul_py (-6514236241/10000000000) (-1302658369/2000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-129192757/10000000000) (129192757/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3737559377/5000000000) := sin_encl2 _ (4099/1024) (iadd (-7698065633/10000000000) (-3737559377/5000000000) (imul_py (-7587142163/10000000000) (-474127639/625000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11092347/1000000000) (11092347/1000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-399006193/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3737559377/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1735053461/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1634244397/10000000000) := imul_px (-1735053461/10000000000) (-1634244397/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2010491183/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1913530911/10000000000) := imul_px (-2010491183/10000000000) (-1913530911/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-433182371/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-71878823/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2161978703/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (163507461/500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp167 rp168 h1 h2
  have hx14r : (932477919202599793/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4666843005259962793/128000000000000000) := imul_nn (932477919202599793/25600000000000000) (4666843005259962793/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5252257/1048576) (5288799/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5147/1024) (18271/1048576) (by norm_num) hx14
  have hc14r : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325417531/1000000000) := cos_encl2 _ (5147/1024) (isub (2922251691/10000000000) (325417531/1000000000) (imul_nn (1543989537/5000000000) (3088447927/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-165727383/10000000000) (165727383/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4727932861/5000000000) := sin_encl2 _ (5147/1024) (iadd (-9564939427/10000000000) (-4727932861/5000000000) (imul_py (-2377781127/2500000000) (-9509680641/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-53814919/10000000000) (53814919/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (325417531/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4727932861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (359589353/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (81755093/1000000000) := imul_nn (359589353/5000000000) (81755093/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2403012859/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1163564607/5000000000) := imul_px (-2403012859/10000000000) (-1163564607/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1446733149/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-166255119/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-60258539/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (471510003/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp169 rp170 h1 h2
  have hx15r : (76548455034529627357/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149651508574240673/4000000000000000) := imul_nn (76548455034529627357/2048000000000000000) (149651508574240673/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3125307/524288) (3144133/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12245/2048) (9413/524288) (by norm_num) hx15
  have hc15r : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9594698577/10000000000) := cos_encl2 _ (12245/2048) (isub (9485612757/10000000000) (9594698577/10000000000) (imul_nn (9539386807/10000000000) (9540924527/10000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-1075481/200000000) (1075481/200000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705835823/2500000000) := sin_encl2 _ (12245/2048) (iadd (-316641911/1000000000) (-705835823/2500000000) (imul_py (-599024513/2000000000) (-2994639837/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-34259309/2000000000) (34259309/2000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9594698577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-705835823/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2250435903/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1162495687/5000000000) := imul_nn (2250435903/10000000000) (1162495687/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-191822001/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-669830539/10000000000) := imul_px (-191822001/2500000000) (-669830539/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (401851377/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (124530071/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-12604027/125000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (273189467/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp171 rp172 h1 h2
  have hx16r : (39186382705762673407/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9805953163384710843/256000000000000000) := imul_nn (39186382705762673407/1024000000000000000) (9805953163384710843/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (596039/1048576) (634809/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (601/1024) (19385/1048576) (by norm_num) hx16
  have hc16r : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8428915947/10000000000) := cos_encl2 _ (601/1024) (isub (4111366741/5000000000) (8428915947/10000000000) (imul_nn (8325113277/10000000000) (1040817019/1250000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-20475959/2000000000) (20475959/2000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5691873949/10000000000) := sin_encl2 _ (601/1024) (iadd (5383062641/10000000000) (5691873949/10000000000) (imul_nn (5536995121/10000000000) (5537941469/10000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-481039/31250000) (481039/31250000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8428915947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5691873949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (942534313/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (61707859/312500000) := imul_nn (942534313/5000000000) (61707859/312500000) hp16 hc16 (by norm_num)
  have hi16 : (308517919/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1333441623/10000000000) := imul_nn (308517919/2500000000) (1333441623/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (134438569/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (247945789/625000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (56437379/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (160663109/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp173 rp174 h1 h2
  have hx17r : (20021610399102621673/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40081469178375949317/1024000000000000000) := imul_nn (20021610399102621673/512000000000000000) (40081469178375949317/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1473869/1048576) (1513139/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (2917/2048) (19635/1048576) (by norm_num) hx17
  have hc17r : (1274062071/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (822407629/5000000000) := cos_encl2 _ (2917/2048) (isub (1274062071/10000000000) (822407629/5000000000) (imul_nn (729655359/5000000000) (1459566611/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-185248647/10000000000) (185248647/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (493192223/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9920240813/10000000000) := sin_encl2 _ (2917/2048) (iadd (493192223/500000000) (9920240813/10000000000) (imul_nn (4945587711/5000000000) (9892909851/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-13665481/5000000000) (13665481/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1274062071/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (822407629/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (493192223/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9920240813/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (141411361/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (373296787/10000000000) := imul_nn (141411361/5000000000) (373296787/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2189625927/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2251434621/10000000000) := imul_nn (2189625927/10000000000) (2251434621/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1485797051/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4340429411/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2415375443/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3858065711/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-517121473/2500000000) (-278586947/2000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (33337606273/10000000000) (53300835561/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (2403993137/5000000000) (6346045379/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (7215421331/2000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (11650789241/2000000000) := iadd (7215421331/2000000000) (11650789241/2000000000) (iadd (31269120381/10000000000) (25953950413/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (20507336543/5000000000) (29982448671/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-1838609441/10000000000) (-566103619/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (37223640759/10000000000) (38274388557/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (3872491767/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (3072483253/1250000000) := isub (3872491767/10000000000) (3072483253/1250000000) (isub (10536720081/2500000000) (61803506783/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-177899251/10000000000) (-2651463/200000000) hM hr17 (by norm_num)
  have u2 := imul_nn (30221755897/10000000000) (31104536703/10000000000) hT hi17 (by norm_num)
  have hY := iadd (15021928323/5000000000) (30971963553/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3903588809/10000000000) (2578627757/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-16764833/156250000) (-1026387153/10000000000) hM hi17 (by norm_num)
  have hYI := isub (2464987981/5000000000) (3115102413/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-382238542557/2000000000) (-381494717121/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (808725357/1250000000) (1726928711/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-71344209903/10000000000) (-26973843581/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (1416644807/10000000000) (243004193/1250000000) hwi hi17 (by norm_num)
  have hZ := iadd (-8740945637/1250000000) (-26001826809/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (7319229/400000000) (32232847/1000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-430292544097/10000000000) (-41766536181/1000000000) hw hi17 (by norm_num)
  have hZI := isub (83569668507/2000000000) (430614872567/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2531042837/1250000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (10744274503/2500000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1402832771/5000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (12112867631/5000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2531042837/1250000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1402832771/5000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (67/128) (17/32) (14147/1024) (1903825/8388608) (2531042837/1250000000) (1402832771/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (28321/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (28321/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp176 rp177 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9815310650331689857/1024000000000000000) := imul_nn (4902976581684185529/512000000000000000) (9815310650331689857/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452589/1048576) (3462483/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (4947/1048576) (by norm_num) hx2
  have hc2r : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9871493431/10000000000) := cos_encl2 _ (6753/2048) (isub (-154472531/156250000) (-9871493431/10000000000) (imul_py (-9878922679/10000000000) (-154356449/156250000) pt175.1 hd2.1 (by norm_num)) (imul_nx (-1463861/2000000000) (1463861/2000000000) pt175.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150479011/1000000000) := sin_encl2 _ (6753/2048) (iadd (-1598021471/10000000000) (-150479011/1000000000) (imul_py (-193926803/1250000000) (-1551397157/10000000000) pt175.2 hd2.1 (by norm_num)) (imul_nx (-46607047/10000000000) (46607047/10000000000) pt175.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9871493431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-150479011/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1747657599/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6942501291/10000000000) := imul_px (-1747657599/2500000000) (-6942501291/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-564986043/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-211660117/2000000000) := imul_px (-564986043/5000000000) (-211660117/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (752342401/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3057498709/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-564986043/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-211660117/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp179 rp180 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31113798627394720679/2048000000000000000) := imul_nn (7771034023887283583/512000000000000000) (31113798627394720679/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1369119/524288) (1376737/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (3809/524288) (by norm_num) hx3
  have hc3r : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078378979/1250000000) := cos_encl2 _ (5363/2048) (isub (-8699828507/10000000000) (-1078378979/1250000000) (imul_py (-8663544489/10000000000) (-173266317/200000000) pt178.1 hd3.1 (by norm_num)) (imul_px (-18142009/5000000000) (18142009/5000000000) pt178.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (40457903/80000000) := sin_encl2 _ (5363/2048) (iadd (616402899/1250000000) (40457903/80000000) (imul_nn (4994164631/10000000000) (1248574109/2500000000) pt178.2 hd3.1 (by norm_num)) (imul_nx (-62941439/10000000000) (62941439/10000000000) pt178.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078378979/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (40457903/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1255712449/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2469125559/5000000000) := imul_px (-1255712449/2500000000) (-2469125559/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2822711091/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2919798501/10000000000) := imul_nn (2822711091/10000000000) (2919798501/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-7865157/39062500) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1880752409/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (338547801/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (465374479/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp182 rp183 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963062130065080519/102400000000000000) := imul_nn (9805953163374949413/512000000000000000) (1963062130065080519/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317397/1048576) (336939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (9771/1048576) (by norm_num) hx4
  have hc4r : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4772892207/5000000000) := cos_encl2 _ (639/2048) (isub (948816141/1000000000) (4772892207/5000000000) (imul_nn (9516766313/10000000000) (9517179511/10000000000) pt181.1 hd4.1 (by norm_num)) (imul_px (-28604903/10000000000) (28604903/10000000000) pt181.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3158422879/10000000000) := sin_encl2 _ (639/2048) (iadd (745230187/2500000000) (3158422879/10000000000) (imul_nn (122784207/400000000) (767434613/2500000000) pt181.2 hd4.1 (by norm_num)) (imul_px (-88684427/10000000000) (88684427/10000000000) pt181.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4772892207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3158422879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (18331939/39062500) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (954578669/2000000000) := imul_nn (18331939/39062500) (954578669/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (737202397/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1579211817/10000000000) := imul_nn (737202397/5000000000) (1579211817/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (5233391/19531250) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (361517617/1250000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3167143799/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3440709733/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp185 rp186 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558089111807135179/204800000000000000) := imul_nn (22768718147192013549/1024000000000000000) (4558089111807135179/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3549691/1048576) (3572229/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (11269/1048576) (by norm_num) hx5
  have hc5r : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-965053047/1000000000) := cos_encl2 _ (6955/2048) (isub (-970518269/1000000000) (-965053047/1000000000) (imul_py (-967813603/1000000000) (-967757713/1000000000) pt184.1 hd5.1 (by norm_num)) (imul_nx (-1352333/500000000) (1352333/500000000) pt184.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2412525111/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2620691449/10000000000) (-2412525111/10000000000) (imul_py (-629170237/2500000000) (-629133903/2500000000) pt184.2 hd5.1 (by norm_num)) (imul_nx (-104010501/10000000000) (104010501/10000000000) pt184.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-965053047/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2412525111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-434029133/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2130960343/5000000000) := imul_px (-434029133/1000000000) (-2130960343/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1172009301/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-532716347/5000000000) := imul_px (-1172009301/10000000000) (-532716347/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-830397569/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-5479119/40000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (997567249/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2375277039/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp188 rp189 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10148883985606590269/409600000000000000) := imul_nn (25348021211156080787/1024000000000000000) (10148883985606590269/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1547707/262144) (1553989/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (3141/262144) (by norm_num) hx6
  have hc6r : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9376483247/10000000000) := cos_encl2 _ (3029/512) (isub (2322447173/2500000000) (9376483247/10000000000) (imul_nn (9332800973/10000000000) (4666735483/5000000000) pt187.1 hd6.1 (by norm_num)) (imul_nx (-43012281/10000000000) (43012281/10000000000) pt187.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1738830521/5000000000) := sin_encl2 _ (3029/512) (iadd (-3701585359/10000000000) (-1738830521/5000000000) (imul_py (-897438011/2500000000) (-3589494357/10000000000) pt187.2 hd6.1 (by norm_num)) (imul_px (-22366663/2000000000) (22366663/2000000000) pt187.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9376483247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1738830521/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (186991011/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1913967257/5000000000) := imul_nn (186991011/500000000) (1913967257/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-188895799/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1400013231/10000000000) := imul_px (-188895799/1250000000) (-1400013231/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1039512541/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (614538691/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (241984053/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (15238497/156250000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp191 rp192 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13777530332855188371/512000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (13777530332855188371/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835889/1048576) (1862799/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (13455/1048576) (by norm_num) hx7
  have hc7r : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1790723789/10000000000) := cos_encl2 _ (903/512) (isub (-2042756621/10000000000) (-1790723789/10000000000) (imul_py (-479204777/2500000000) (-958330651/5000000000) pt190.1 hd7.1 (by norm_num)) (imul_px (-125937513/10000000000) (125937513/10000000000) pt190.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (614947941/625000000) := sin_encl2 _ (903/512) (iadd (9789167009/10000000000) (614947941/625000000) (imul_nn (4906881517/5000000000) (9814571031/10000000000) pt190.2 hd7.1 (by norm_num)) (imul_nx (-983841/400000000) (983841/400000000) pt190.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1790723789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (614947941/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-386044861/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-6666181/100000000) := imul_px (-386044861/5000000000) (-6666181/100000000) hp7 hc7 (by norm_num)
  have hi7 : (911033287/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3718856997/10000000000) := imul_nn (911033287/2500000000) (3718856997/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (4084173/31250000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (223942083/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2064050627/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (938824161/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp194 rp195 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58891863901939869367/2048000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (58891863901939869367/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770295/1048576) (3799113/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (14409/1048576) (by norm_num) hx8
  have hc8r : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8862900193/10000000000) := cos_encl2 _ (231/64) (isub (-8987665891/10000000000) (-8862900193/10000000000) (imul_py (-22314261/25000000) (-2231215421/2500000000) pt193.1 hd8.1 (by norm_num)) (imul_nx (-61961491/10000000000) (61961491/10000000000) pt193.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548250201/1250000000) := sin_encl2 _ (231/64) (iadd (-926346469/2000000000) (-548250201/1250000000) (imul_py (-2254539919/5000000000) (-901730823/2000000000) pt193.2 hd8.1 (by norm_num)) (imul_nx (-122652507/10000000000) (122652507/10000000000) pt193.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8862900193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-548250201/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-635524207/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3083012349/10000000000) := imul_px (-635524207/2000000000) (-3083012349/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-818782669/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-190712081/1250000000) := imul_px (-818782669/5000000000) (-190712081/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-74827427/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-258295137/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (622633979/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3168424157/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp197 rp198 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62227597254764320631/2048000000000000000) := imul_nn (7771034023890565687/256000000000000000) (62227597254764320631/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476477/1048576) (5506947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (15235/1048576) (by norm_num) hx9
  have hc9r : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1284282913/2500000000) := cos_encl2 _ (5363/1024) (isub (4885140643/10000000000) (1284282913/2500000000) (imul_nn (626358959/1250000000) (5011400623/10000000000) pt196.1 hd9.1 (by norm_num)) (imul_nx (-125731029/10000000000) (125731029/10000000000) pt196.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85799367/100000000) := sin_encl2 _ (5363/1024) (iadd (-8726473657/10000000000) (-85799367/100000000) (imul_py (-8653661873/10000000000) (-2163187121/2500000000) pt196.2 hd9.1 (by norm_num)) (imul_px (-9101473/1250000000) (9101473/1250000000) pt196.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1284282913/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-85799367/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (200083199/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (856189017/5000000000) := imul_nn (200083199/1250000000) (856189017/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-145441297/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2811302777/10000000000) := imul_px (-145441297/500000000) (-2811302777/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-270020083/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (420902349/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-52286253/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (17856069/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp200 rp201 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32605756209354819549/1024000000000000000) := imul_nn (3257467131057352717/102400000000000000) (32605756209354819549/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (446711/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (16119/1048576) (by norm_num) hx10
  have hc10r : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1846000669/2000000000) := cos_encl2 _ (841/2048) (isub (9106187671/10000000000) (1846000669/2000000000) (imul_nn (4583776927/5000000000) (4584318581/5000000000) pt199.1 hd10.1 (by norm_num)) (imul_px (-61366183/10000000000) (61366183/10000000000) pt199.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2066473203/5000000000) := sin_encl2 _ (841/2048) (iadd (120330909/312500000) (2066473203/5000000000) (imul_nn (498941489/1250000000) (1996001791/5000000000) pt199.2 hd10.1 (by norm_num)) (imul_px (-17617853/1250000000) (17617853/1250000000) pt199.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1846000669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2066473203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1414144731/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1459392347/5000000000) := imul_nn (1414144731/5000000000) (1459392347/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1195953887/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1306953017/10000000000) := imul_nn (1195953887/10000000000) (1306953017/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2558269379/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3339687043/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (777663863/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1664074397/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp203 rp204 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67910792020947927423/2048000000000000000) := imul_nn (16961512212132649399/512000000000000000) (67910792020947927423/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (914375/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (8391/524288) (by norm_num) hx11
  have hc11r : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-140756789/1000000000) := cos_encl2 _ (3539/2048) (isub (-1723911243/10000000000) (-140756789/1000000000) (imul_py (-782919919/5000000000) (-313127859/2000000000) pt202.1 hd11.1 (by norm_num)) (imul_px (-31614281/2000000000) (31614281/2000000000) pt202.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950853529/5000000000) := sin_encl2 _ (3539/2048) (iadd (9850320961/10000000000) (4950853529/5000000000) (imul_nn (9875381543/10000000000) (2469161619/2500000000) pt202.2 hd11.1 (by norm_num)) (imul_nx (-12530291/5000000000) (12530291/5000000000) pt202.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-140756789/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4950853529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-519779007/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-208260483/5000000000) := imul_px (-519779007/10000000000) (-208260483/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (728715331/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (373184777/1250000000) := imul_nn (728715331/2500000000) (373184777/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (509622593/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2923166077/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3692525187/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4649552613/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp206 rp207 h1 h2
  have hx12r : (35153974374537580261/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70375041228671238653/2048000000000000000) := imul_nn (35153974374537580261/1024000000000000000) (70375041228671238653/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3055679/1048576) (3090369/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (17345/1048576) (by norm_num) hx12
  have hc12r : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9742398839/10000000000) := cos_encl2 _ (3001/1024) (isub (-61331261/62500000) (-9742398839/10000000000) (imul_py (-9778369191/10000000000) (-611064463/625000000) pt205.1 hd12.1 (by norm_num)) (imul_px (-34632569/10000000000) (34632569/10000000000) pt205.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (563857179/2500000000) := sin_encl2 _ (3001/1024) (iadd (96582243/500000000) (563857179/2500000000) (imul_nn (2093393569/10000000000) (2093680007/10000000000) pt205.2 hd12.1 (by norm_num)) (imul_nx (-161748709/10000000000) (161748709/10000000000) pt205.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9742398839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (563857179/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-708192827/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2758315347/10000000000) := imul_px (-708192827/2500000000) (-2758315347/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (34181043/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (32554329/500000000) := imul_nn (34181043/625000000) (32554329/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-99285117/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (16485073/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (271323/640000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5300639193/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp209 rp210 h1 h2
  have hx13r : (36286338559995094053/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264193075269348003/204800000000000000) := imul_nn (36286338559995094053/1024000000000000000) (7264193075269348003/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4214719/1048576) (4250689/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (17985/1048576) (by norm_num) hx13
  have hc13r : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6120223001/10000000000) := cos_encl2 _ (8267/2048) (isub (-1597197369/2500000000) (-6120223001/10000000000) (imul_py (-6254966269/10000000000) (-6107467/9765625) pt208.1 hd13.1 (by norm_num)) (imul_nx (-133823207/10000000000) (133823207/10000000000) pt208.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1538767383/2000000000) := sin_encl2 _ (8267/2048) (iadd (-7909552843/10000000000) (-1538767383/2000000000) (imul_py (-1950567177/2500000000) (-156022421/200000000) pt208.2 hd13.1 (by norm_num)) (imul_nx (-21456827/2000000000) (21456827/2000000000) pt208.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6120223001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1538767383/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1771932339/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-415941901/2500000000) := imul_px (-1771932339/10000000000) (-415941901/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-1096858217/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-418310137/2000000000) := imul_px (-1096858217/5000000000) (-418310137/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-102648531/400000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-749458437/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2045705441/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (802272127/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp212 rp213 h1 h2
  have hx14r : (466684300525672313/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9342592829007380099/256000000000000000) := imul_nn (466684300525672313/12800000000000000) (9342592829007380099/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5288479/1048576) (5325281/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (18401/1048576) (by norm_num) hx14
  have hc14r : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (358118519/1000000000) := cos_encl2 _ (10365/2048) (isub (3250803751/10000000000) (358118519/1000000000) (imul_nn (3415731459/10000000000) (1708128741/5000000000) pt211.1 hd14.1 (by norm_num)) (imul_nx (-41231927/2500000000) (41231927/2500000000) pt211.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373478529/400000000) := sin_encl2 _ (10365/2048) (iadd (-2364577789/2500000000) (-373478529/400000000) (imul_py (-587397547/625000000) (-9396913629/10000000000) pt211.2 hd14.1 (by norm_num)) (imul_px (-14987601/2500000000) (14987601/2500000000) pt211.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (358118519/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-373478529/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (425541919/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (478556259/5000000000) := imul_nn (425541919/5000000000) (478556259/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-631960337/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2444484229/10000000000) := imul_px (-631960337/2500000000) (-2444484229/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1715129437/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-135451089/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-482135907/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (764604279/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp215 rp216 h1 h2
  have hx15r : (38310786194979680837/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299588631818128939/8000000000000000) := imul_nn (38310786194979680837/1024000000000000000) (299588631818128939/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3143965/524288) (3162851/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (9443/524288) (by norm_num) hx15
  have hc15r : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9689388493/10000000000) := cos_encl2 _ (6159/1024) (isub (959225019/1000000000) (9689388493/10000000000) (imul_nn (301251169/312500000) (385664051/400000000) pt214.1 hd15.1 (by norm_num)) (imul_nx (-23893609/5000000000) (23893609/5000000000) pt214.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239562081/5000000000) := sin_encl2 _ (6159/1024) (iadd (-353358259/1250000000) (-1239562081/5000000000) (imul_py (-2653210293/10000000000) (-2652779941/10000000000) pt214.2 hd15.1 (by norm_num)) (imul_px (-173655779/10000000000) (173655779/10000000000) pt214.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9689388493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1239562081/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (242485841/1000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (250179077/1000000000) := imul_nn (242485841/1000000000) (250179077/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-45618381/625000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-626706451/10000000000) := imul_px (-45618381/625000000) (-626706451/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (709728973/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (979993207/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1212030003/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (34474457/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp218 rp219 h1 h2
  have hx16r : (19611906326756448887/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19630621300644546249/512000000000000000) := imul_nn (19611906326756448887/512000000000000000) (19630621300644546249/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (634511/1048576) (673137/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (19313/1048576) (by norm_num) hx16
  have hc16r : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4112869691/5000000000) := cos_encl2 _ (1277/2048) (isub (4004635069/5000000000) (4112869691/5000000000) (imul_nn (8116816267/10000000000) (8118193253/10000000000) pt217.1 hd16.1 (by norm_num)) (imul_px (-107546129/10000000000) (107546129/10000000000) pt217.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5988610531/10000000000) := sin_encl2 _ (1277/2048) (iadd (2844286643/5000000000) (5988610531/10000000000) (imul_nn (5838096703/10000000000) (2919543557/5000000000) pt217.2 hd16.1 (by norm_num)) (imul_px (-149523417/10000000000) (149523417/10000000000) pt217.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4112869691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5988610531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (979705351/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2056435827/10000000000) := imul_nn (979705351/5000000000) (2056435827/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (695834401/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1497153347/10000000000) := imul_nn (695834401/5000000000) (1497153347/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (106765587/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4016422241/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (179638799/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (65402047/400000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp221 rp222 h1 h2
  have hx17r : (10020367294587497393/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80239435117041440631/2048000000000000000) := imul_nn (10020367294587497393/256000000000000000) (80239435117041440631/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (189077/131072) (194027/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (2993/2048) (2475/131072) (by norm_num) hx17
  have hc17r : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (639612781/5000000000) := cos_encl2 _ (2993/2048) (isub (451816211/5000000000) (639612781/5000000000) (imul_nn (1091331693/10000000000) (1091526291/10000000000) pt220.1 hd17.1 (by norm_num)) (imul_px (-187699271/10000000000) (187699271/10000000000) pt220.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992172207/2000000000) := sin_encl2 _ (2993/2048) (iadd (4958933427/5000000000) (1992172207/2000000000) (imul_nn (4969238937/5000000000) (1988050003/2000000000) pt220.2 hd17.1 (by norm_num)) (imul_px (-1030551/500000000) (1030551/500000000) pt220.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (639612781/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1992172207/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (214365167/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (310257957/10000000000) := imul_nn (214365167/10000000000) (310257957/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1176388283/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2415865101/10000000000) := imul_nn (1176388283/5000000000) (2415865101/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1441752421/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2163340099/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (506483073/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1012729069/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp224 rp225 h1 h2
  have hx18r : (5111261157367966741/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4092910927770131813/102400000000000000) := imul_nn (5111261157367966741/128000000000000000) (4092910927770131813/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2340631/1048576) (2381033/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4611/2048) (20201/1048576) (by norm_num) hx18
  have hc18r : (-6442846769/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3071119737/5000000000) := cos_encl2 _ (4611/2048) (isub (-6442846769/10000000000) (-3071119737/5000000000) (imul_py (-6293127041/10000000000) (-3145979601/5000000000) pt223.1 hd18.1 (by norm_num)) (imul_px (-9357483/625000000) (9357483/625000000) pt223.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (191221037/250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (986595007/1250000000) := sin_encl2 _ (4611/2048) (iadd (191221037/250000000) (986595007/1250000000) (imul_nn (7770079673/10000000000) (7771521863/10000000000) pt223.2 hd18.1 (by norm_num)) (imul_nx (-121238193/10000000000) (121238193/10000000000) pt223.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6442846769/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3071119737/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (191221037/250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (986595007/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1518594417/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1415413763/10000000000) := imul_px (-1518594417/10000000000) (-1415413763/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (440648543/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (465085613/2500000000) := imul_nn (440648543/2500000000) (465085613/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (54596417/400000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (582253287/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4295009537/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (738907341/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp227 rp228 h1 h2
  have hx19r : (41654978238254314353/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10423682041124765357/256000000000000000) := imul_nn (41654978238254314353/1024000000000000000) (10423682041124765357/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3124309/1048576) (3165099/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (3071/1024) (20395/1048576) (by norm_num) hx19
  have hc19r : (-9926178257/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934516813/5000000000) := cos_encl2 _ (3071/1024) (isub (-9926178257/10000000000) (-4934516813/5000000000) (imul_py (-9898542121/10000000000) (-4948334881/5000000000) pt226.1 hd19.1 (by norm_num)) (imul_px (-3454517/1250000000) (3454517/1250000000) pt226.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (1228070033/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (322679161/2000000000) := sin_encl2 _ (3071/1024) (iadd (1228070033/10000000000) (322679161/2000000000) (imul_nn (177574817/1250000000) (710433651/5000000000) pt226.2 hd19.1 (by norm_num)) (imul_nx (-192528503/10000000000) (192528503/10000000000) pt226.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9926178257/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4934516813/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (1228070033/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (322679161/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-455444611/2000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1106311073/5000000000) := imul_px (-455444611/2000000000) (-1106311073/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (27533141/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (370138641/10000000000) := imul_nn (27533141/1000000000) (370138641/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-91231263/1000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (698644289/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4570340947/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (6281397369/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-69864429/2000000000) (91231263/2000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (63141224001/10000000000) (43431507541/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-8653447609/2000000000) (-21019910387/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (19524663811/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (45279350623/10000000000) := iadd (19524663811/10000000000) (45279350623/10000000000) (iadd (1962246933/312500000) (87319171397/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1577002319/1250000000) (4830640847/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-628139737/2000000000) (-562366171/2500000000) hM hI19 (by norm_num)
  have f3 := icmul (523129679/1000000000) (7032634179/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-17399188047/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (7570683589/10000000000) := isub (-17399188047/10000000000) (7570683589/10000000000) (isub (-2591638467/2500000000) (12801980379/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (544512481/5000000000) (142326441/1250000000) hM hr19 (by norm_num)
  have u2 := imul_nn (760764347/2000000000) (5118504127/10000000000) hT hi19 (by norm_num)
  have hY := iadd (4892846697/10000000000) (1251423131/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-31490836983/10000000000) (-30568325683/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-185069321/10000000000) (-67757339/5000000000) hM hi19 (by norm_num)
  have hYI := isub (-6271064461/2000000000) (-15191628181/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-478711128831/2500000000) (-955560956001/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1080360413/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (21142953331/500000000) (54506600963/1250000000) hw hr19 (by norm_num)
  have g2 := imul_nn (0) (19994157/2500000000) hwi hi19 (by norm_num)
  have hZ := iadd (21142953331/500000000) (109033196083/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-492044329/10000000000) (0) hwi hr19 (by norm_num)
  have g4 := imul_py (-70875794663/10000000000) (-52619189071/10000000000) hw hi19 (by norm_num)
  have hZI := isub (26063572371/5000000000) (70875794663/10000000000) g3 g4 (by norm_num)
  have hPR2 : (4562687753/2500000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (8949158073/2000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1978932039/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (23559203491/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4562687753/2500000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 19 σ t (1/2) (65/128) (28321/2048) (15035/65536) (4562687753/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (28321/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (28321/2048) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9815310650331689857/1024000000000000000) := imul_nn (4902976581684185529/512000000000000000) (9815310650331689857/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452589/1048576) (3462483/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (4947/1048576) (by norm_num) hx2
  have hc2r : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9871493431/10000000000) := cos_encl2 _ (6753/2048) (isub (-154472531/156250000) (-9871493431/10000000000) (imul_py (-9878922679/10000000000) (-154356449/156250000) pt175.1 hd2.1 (by norm_num)) (imul_nx (-1463861/2000000000) (1463861/2000000000) pt175.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150479011/1000000000) := sin_encl2 _ (6753/2048) (iadd (-1598021471/10000000000) (-150479011/1000000000) (imul_py (-193926803/1250000000) (-1551397157/10000000000) pt175.2 hd2.1 (by norm_num)) (imul_nx (-46607047/10000000000) (46607047/10000000000) pt175.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9871493431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-150479011/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1738219179/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-863126013/1250000000) := imul_px (-1738219179/2500000000) (-863126013/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-224773909/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1052585201/10000000000) := imul_px (-224773909/2000000000) (-1052585201/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (761780821/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (386873987/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-224773909/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1052585201/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31113798627394720679/2048000000000000000) := imul_nn (7771034023887283583/512000000000000000) (31113798627394720679/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1369119/524288) (1376737/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (3809/524288) (by norm_num) hx3
  have hc3r : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078378979/1250000000) := cos_encl2 _ (5363/2048) (isub (-8699828507/10000000000) (-1078378979/1250000000) (imul_py (-8663544489/10000000000) (-173266317/200000000) pt178.1 hd3.1 (by norm_num)) (imul_px (-18142009/5000000000) (18142009/5000000000) pt178.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (40457903/80000000) := sin_encl2 _ (5363/2048) (iadd (616402899/1250000000) (40457903/80000000) (imul_nn (4994164631/10000000000) (1248574109/2500000000) pt178.2 hd3.1 (by norm_num)) (imul_nx (-62941439/10000000000) (62941439/10000000000) pt178.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078378979/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (40457903/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4979923693/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-19584191/40000000) := imul_px (-4979923693/10000000000) (-19584191/40000000) hp3 hc3 (by norm_num)
  have hi3 : (2798587589/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2894845421/10000000000) := imul_nn (2798587589/10000000000) (2894845421/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1932800409/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-900527927/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (418679511/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (92113011/500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963062130065080519/102400000000000000) := imul_nn (9805953163374949413/512000000000000000) (1963062130065080519/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317397/1048576) (336939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (9771/1048576) (by norm_num) hx4
  have hc4r : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4772892207/5000000000) := cos_encl2 _ (639/2048) (isub (948816141/1000000000) (4772892207/5000000000) (imul_nn (9516766313/10000000000) (9517179511/10000000000) pt181.1 hd4.1 (by norm_num)) (imul_px (-28604903/10000000000) (28604903/10000000000) pt181.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3158422879/10000000000) := sin_encl2 _ (639/2048) (iadd (745230187/2500000000) (3158422879/10000000000) (imul_nn (122784207/400000000) (767434613/2500000000) pt181.2 hd4.1 (by norm_num)) (imul_px (-88684427/10000000000) (88684427/10000000000) pt181.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4772892207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3158422879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (580302933/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (295092523/625000000) := imul_nn (580302933/1250000000) (295092523/625000000) hp4 hc4 (by norm_num)
  have hi4 : (29170449/200000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (312440151/2000000000) := imul_nn (29170449/200000000) (312440151/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (541924611/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1460212257/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1566620247/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (136178439/400000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558089111807135179/204800000000000000) := imul_nn (22768718147192013549/1024000000000000000) (4558089111807135179/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3549691/1048576) (3572229/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (11269/1048576) (by norm_num) hx5
  have hc5r : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-965053047/1000000000) := cos_encl2 _ (6955/2048) (isub (-970518269/1000000000) (-965053047/1000000000) (imul_py (-967813603/1000000000) (-967757713/1000000000) pt184.1 hd5.1 (by norm_num)) (imul_nx (-1352333/500000000) (1352333/500000000) pt184.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2412525111/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2620691449/10000000000) (-2412525111/10000000000) (imul_py (-629170237/2500000000) (-629133903/2500000000) pt184.2 hd5.1 (by norm_num)) (imul_nx (-104010501/10000000000) (104010501/10000000000) pt184.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-965053047/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2412525111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-857211879/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4208667723/10000000000) := imul_px (-857211879/2000000000) (-4208667723/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-578682523/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-526060023/5000000000) := imul_px (-578682523/5000000000) (-526060023/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-78821817/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1288243209/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (246984431/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2352340929/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10148883985606590269/409600000000000000) := imul_nn (25348021211156080787/1024000000000000000) (10148883985606590269/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1547707/262144) (1553989/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (3141/262144) (by norm_num) hx6
  have hc6r : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9376483247/10000000000) := cos_encl2 _ (3029/512) (isub (2322447173/2500000000) (9376483247/10000000000) (imul_nn (9332800973/10000000000) (4666735483/5000000000) pt187.1 hd6.1 (by norm_num)) (imul_nx (-43012281/10000000000) (43012281/10000000000) pt187.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1738830521/5000000000) := sin_encl2 _ (3029/512) (iadd (-3701585359/10000000000) (-1738830521/5000000000) (imul_py (-897438011/2500000000) (-3589494357/10000000000) pt187.2 hd6.1 (by norm_num)) (imul_px (-22366663/2000000000) (22366663/2000000000) pt187.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9376483247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1738830521/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3687834729/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1887361961/5000000000) := imul_nn (3687834729/10000000000) (1887361961/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-149016027/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-690276151/5000000000) := imul_px (-149016027/1000000000) (-690276151/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2111398389/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2486480713/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (242857589/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (971788627/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13777530332855188371/512000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (13777530332855188371/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835889/1048576) (1862799/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (13455/1048576) (by norm_num) hx7
  have hc7r : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1790723789/10000000000) := cos_encl2 _ (903/512) (isub (-2042756621/10000000000) (-1790723789/10000000000) (imul_py (-479204777/2500000000) (-958330651/5000000000) pt190.1 hd7.1 (by norm_num)) (imul_px (-125937513/10000000000) (125937513/10000000000) pt190.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (614947941/625000000) := sin_encl2 _ (903/512) (iadd (9789167009/10000000000) (614947941/625000000) (imul_nn (4906881517/5000000000) (9814571031/10000000000) pt190.2 hd7.1 (by norm_num)) (imul_nx (-983841/400000000) (983841/400000000) pt190.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1790723789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (614947941/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-760440911/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-26262421/400000000) := imul_px (-760440911/10000000000) (-26262421/400000000) hp7 hc7 (by norm_num)
  have hi7 : (897288107/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (366274919/1000000000) := imul_nn (897288107/2500000000) (366274919/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (675478739/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (457480047/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (2037433803/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4634537817/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58891863901939869367/2048000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (58891863901939869367/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770295/1048576) (3799113/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (14409/1048576) (by norm_num) hx8
  have hc8r : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8862900193/10000000000) := cos_encl2 _ (231/64) (isub (-8987665891/10000000000) (-8862900193/10000000000) (imul_py (-22314261/25000000) (-2231215421/2500000000) pt193.1 hd8.1 (by norm_num)) (imul_nx (-61961491/10000000000) (61961491/10000000000) pt193.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548250201/1250000000) := sin_encl2 _ (231/64) (iadd (-926346469/2000000000) (-548250201/1250000000) (imul_py (-2254539919/5000000000) (-901730823/2000000000) pt193.2 hd8.1 (by norm_num)) (imul_nx (-122652507/10000000000) (122652507/10000000000) pt193.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8862900193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-548250201/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-781603879/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-758332931/2500000000) := imul_px (-781603879/2500000000) (-758332931/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1611176923/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-300222219/2000000000) := imul_px (-1611176923/10000000000) (-300222219/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-887729019/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-75213221/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2463690683/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1566713361/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62227597254764320631/2048000000000000000) := imul_nn (7771034023890565687/256000000000000000) (62227597254764320631/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476477/1048576) (5506947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (15235/1048576) (by norm_num) hx9
  have hc9r : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1284282913/2500000000) := cos_encl2 _ (5363/1024) (isub (4885140643/10000000000) (1284282913/2500000000) (imul_nn (626358959/1250000000) (5011400623/10000000000) pt196.1 hd9.1 (by norm_num)) (imul_nx (-125731029/10000000000) (125731029/10000000000) pt196.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85799367/100000000) := sin_encl2 _ (5363/1024) (iadd (-8726473657/10000000000) (-85799367/100000000) (imul_py (-8653661873/10000000000) (-2163187121/2500000000) pt196.2 hd9.1 (by norm_num)) (imul_px (-9101473/1250000000) (9101473/1250000000) pt196.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1284282913/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-85799367/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (393355839/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1683234519/10000000000) := imul_nn (393355839/2500000000) (1683234519/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2859319691/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2763456323/10000000000) := imul_px (-2859319691/10000000000) (-2763456323/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-101017341/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (479822983/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-24726813/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (369970399/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32605756209354819549/1024000000000000000) := imul_nn (3257467131057352717/102400000000000000) (32605756209354819549/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (446711/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (16119/1048576) (by norm_num) hx10
  have hc10r : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1846000669/2000000000) := cos_encl2 _ (841/2048) (isub (9106187671/10000000000) (1846000669/2000000000) (imul_nn (4583776927/5000000000) (4584318581/5000000000) pt199.1 hd10.1 (by norm_num)) (imul_px (-61366183/10000000000) (61366183/10000000000) pt199.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2066473203/5000000000) := sin_encl2 _ (841/2048) (iadd (120330909/312500000) (2066473203/5000000000) (imul_nn (498941489/1250000000) (1996001791/5000000000) pt199.2 hd10.1 (by norm_num)) (imul_px (-17617853/1250000000) (17617853/1250000000) pt199.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1846000669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2066473203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2777866571/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (573349621/2000000000) := imul_nn (2777866571/10000000000) (573349621/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1174632359/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (320913109/2500000000) := imul_nn (1174632359/10000000000) (320913109/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2575831889/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (209160693/625000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (779003351/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (330724567/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67910792020947927423/2048000000000000000) := imul_nn (16961512212132649399/512000000000000000) (67910792020947927423/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (914375/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (8391/524288) (by norm_num) hx11
  have hc11r : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-140756789/1000000000) := cos_encl2 _ (3539/2048) (isub (-1723911243/10000000000) (-140756789/1000000000) (imul_py (-782919919/5000000000) (-313127859/2000000000) pt202.1 hd11.1 (by norm_num)) (imul_px (-31614281/2000000000) (31614281/2000000000) pt202.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950853529/5000000000) := sin_encl2 _ (3539/2048) (iadd (9850320961/10000000000) (4950853529/5000000000) (imul_nn (9875381543/10000000000) (2469161619/2500000000) pt202.2 hd11.1 (by norm_num)) (imul_nx (-12530291/5000000000) (12530291/5000000000) pt202.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-140756789/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4950853529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-510132339/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-204395363/5000000000) := imul_px (-510132339/10000000000) (-204395363/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (114430569/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (732517553/2500000000) := imul_nn (114430569/400000000) (732517553/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (41313991/200000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1468890181/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (454970947/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4583693047/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35153974374537580261/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70375041228671238653/2048000000000000000) := imul_nn (35153974374537580261/1024000000000000000) (70375041228671238653/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3055679/1048576) (3090369/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (17345/1048576) (by norm_num) hx12
  have hc12r : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9742398839/10000000000) := cos_encl2 _ (3001/1024) (isub (-61331261/62500000) (-9742398839/10000000000) (imul_py (-9778369191/10000000000) (-611064463/625000000) pt205.1 hd12.1 (by norm_num)) (imul_px (-34632569/10000000000) (34632569/10000000000) pt205.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (563857179/2500000000) := sin_encl2 _ (3001/1024) (iadd (96582243/500000000) (563857179/2500000000) (imul_nn (2093393569/10000000000) (2093680007/10000000000) pt205.2 hd12.1 (by norm_num)) (imul_nx (-161748709/10000000000) (161748709/10000000000) pt205.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9742398839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (563857179/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-555661543/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-270528363/1000000000) := imul_px (-555661543/2000000000) (-270528363/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (16761937/312500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (638568621/10000000000) := imul_nn (16761937/312500000) (638568621/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-142521633/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (58124183/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (104403739/250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1305565417/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36286338559995094053/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264193075269348003/204800000000000000) := imul_nn (36286338559995094053/1024000000000000000) (7264193075269348003/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4214719/1048576) (4250689/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (17985/1048576) (by norm_num) hx13
  have hc13r : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6120223001/10000000000) := cos_encl2 _ (8267/2048) (isub (-1597197369/2500000000) (-6120223001/10000000000) (imul_py (-6254966269/10000000000) (-6107467/9765625) pt208.1 hd13.1 (by norm_num)) (imul_nx (-133823207/10000000000) (133823207/10000000000) pt208.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1538767383/2000000000) := sin_encl2 _ (8267/2048) (iadd (-7909552843/10000000000) (-1538767383/2000000000) (imul_py (-1950567177/2500000000) (-156022421/200000000) pt208.2 hd13.1 (by norm_num)) (imul_nx (-21456827/2000000000) (21456827/2000000000) pt208.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6120223001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1538767383/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-868389323/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1630759609/10000000000) := imul_px (-868389323/5000000000) (-1630759609/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2150194889/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2050055771/10000000000) := imul_px (-2150194889/10000000000) (-2050055771/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2449386811/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1398262877/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2025954671/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3172205897/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (466684300525672313/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9342592829007380099/256000000000000000) := imul_nn (466684300525672313/12800000000000000) (9342592829007380099/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5288479/1048576) (5325281/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (18401/1048576) (by norm_num) hx14
  have hc14r : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (358118519/1000000000) := cos_encl2 _ (10365/2048) (isub (3250803751/10000000000) (358118519/1000000000) (imul_nn (3415731459/10000000000) (1708128741/5000000000) pt211.1 hd14.1 (by norm_num)) (imul_nx (-41231927/2500000000) (41231927/2500000000) pt211.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373478529/400000000) := sin_encl2 _ (10365/2048) (iadd (-2364577789/2500000000) (-373478529/400000000) (imul_py (-587397547/625000000) (-9396913629/10000000000) pt211.2 hd14.1 (by norm_num)) (imul_px (-14987601/2500000000) (14987601/2500000000) pt211.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (358118519/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-373478529/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (833716279/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (937581147/10000000000) := imul_nn (833716279/10000000000) (937581147/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2476256811/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-23946011/100000000) := imul_px (-2476256811/10000000000) (-23946011/100000000) hp14 hs14 (by norm_num)
  have hS14 : (-403917633/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-46068173/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-22515107/500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (777604797/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (38310786194979680837/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299588631818128939/8000000000000000) := imul_nn (38310786194979680837/1024000000000000000) (299588631818128939/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3143965/524288) (3162851/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (9443/524288) (by norm_num) hx15
  have hc15r : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9689388493/10000000000) := cos_encl2 _ (6159/1024) (isub (959225019/1000000000) (9689388493/10000000000) (imul_nn (301251169/312500000) (385664051/400000000) pt214.1 hd15.1 (by norm_num)) (imul_nx (-23893609/5000000000) (23893609/5000000000) pt214.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239562081/5000000000) := sin_encl2 _ (6159/1024) (iadd (-353358259/1250000000) (-1239562081/5000000000) (imul_py (-2653210293/10000000000) (-2652779941/10000000000) pt214.2 hd15.1 (by norm_num)) (imul_px (-173655779/10000000000) (173655779/10000000000) pt214.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9689388493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1239562081/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1187047833/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (244941723/1000000000) := imul_nn (1187047833/5000000000) (244941723/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-357307093/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-306793391/5000000000) := imul_px (-357307093/5000000000) (-306793391/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (379212567/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (3977471/20000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-582458163/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (32803603/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (19611906326756448887/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19630621300644546249/512000000000000000) := imul_nn (19611906326756448887/512000000000000000) (19630621300644546249/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (634511/1048576) (673137/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (19313/1048576) (by norm_num) hx16
  have hc16r : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4112869691/5000000000) := cos_encl2 _ (1277/2048) (isub (4004635069/5000000000) (4112869691/5000000000) (imul_nn (8116816267/10000000000) (8118193253/10000000000) pt217.1 hd16.1 (by norm_num)) (imul_px (-107546129/10000000000) (107546129/10000000000) pt217.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5988610531/10000000000) := sin_encl2 _ (1277/2048) (iadd (2844286643/5000000000) (5988610531/10000000000) (imul_nn (5838096703/10000000000) (2919543557/5000000000) pt217.2 hd16.1 (by norm_num)) (imul_px (-149523417/10000000000) (149523417/10000000000) pt217.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4112869691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5988610531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (479356189/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (251546351/1250000000) := imul_nn (479356189/2500000000) (251546351/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (68092417/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (293014511/2000000000) := imul_nn (68092417/500000000) (293014511/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (267584989/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1000276577/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (98466007/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (162909057/1000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (10020367294587497393/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80239435117041440631/2048000000000000000) := imul_nn (10020367294587497393/256000000000000000) (80239435117041440631/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (189077/131072) (194027/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (2993/2048) (2475/131072) (by norm_num) hx17
  have hc17r : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (639612781/5000000000) := cos_encl2 _ (2993/2048) (isub (451816211/5000000000) (639612781/5000000000) (imul_nn (1091331693/10000000000) (1091526291/10000000000) pt220.1 hd17.1 (by norm_num)) (imul_px (-187699271/10000000000) (187699271/10000000000) pt220.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992172207/2000000000) := sin_encl2 _ (2993/2048) (iadd (4958933427/5000000000) (1992172207/2000000000) (imul_nn (4969238937/5000000000) (1988050003/2000000000) pt220.2 hd17.1 (by norm_num)) (imul_px (-1030551/500000000) (1030551/500000000) pt220.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (639612781/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1992172207/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (209672393/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (303466033/10000000000) := imul_nn (209672393/10000000000) (303466033/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (143829423/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (590744719/2500000000) := imul_nn (143829423/625000000) (590744719/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2885522283/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4304572341/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1249101391/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1996034723/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp229 rp230 h1 h2
  have hx18r : (5111261157367966741/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4092910927770131813/102400000000000000) := imul_nn (5111261157367966741/128000000000000000) (4092910927770131813/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2340631/1048576) (2381033/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4611/2048) (20201/1048576) (by norm_num) hx18
  have hc18r : (-6442846769/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3071119737/5000000000) := cos_encl2 _ (4611/2048) (isub (-6442846769/10000000000) (-3071119737/5000000000) (imul_py (-6293127041/10000000000) (-3145979601/5000000000) pt223.1 hd18.1 (by norm_num)) (imul_px (-9357483/625000000) (9357483/625000000) pt223.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (191221037/250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (986595007/1250000000) := sin_encl2 _ (4611/2048) (iadd (191221037/250000000) (986595007/1250000000) (imul_nn (7770079673/10000000000) (7771521863/10000000000) pt223.2 hd18.1 (by norm_num)) (imul_nx (-121238193/10000000000) (121238193/10000000000) pt223.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6442846769/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3071119737/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (191221037/250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (986595007/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-742343719/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-276762079/2000000000) := imul_px (-742343719/5000000000) (-276762079/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (1723238957/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1818804967/10000000000) := imul_nn (1723238957/10000000000) (1818804967/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (280166969/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1460380973/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4221441739/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5810874413/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp231 rp232 h1 h2
  have hx19r : (41654978238254314353/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10423682041124765357/256000000000000000) := imul_nn (41654978238254314353/1024000000000000000) (10423682041124765357/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3124309/1048576) (3165099/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (3071/1024) (20395/1048576) (by norm_num) hx19
  have hc19r : (-9926178257/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934516813/5000000000) := cos_encl2 _ (3071/1024) (isub (-9926178257/10000000000) (-4934516813/5000000000) (imul_py (-9898542121/10000000000) (-4948334881/5000000000) pt226.1 hd19.1 (by norm_num)) (imul_px (-3454517/1250000000) (3454517/1250000000) pt226.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (1228070033/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (322679161/2000000000) := sin_encl2 _ (3071/1024) (iadd (1228070033/10000000000) (322679161/2000000000) (imul_nn (177574817/1250000000) (710433651/5000000000) pt226.2 hd19.1 (by norm_num)) (imul_nx (-192528503/10000000000) (192528503/10000000000) pt226.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9926178257/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4934516813/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (1228070033/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (322679161/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2225436843/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-540576313/2500000000) := imul_px (-2225436843/10000000000) (-540576313/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (134535071/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (361721337/10000000000) := imul_nn (134535071/5000000000) (361721337/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-412300999/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (379228347/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4490511881/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (24690383/40000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-74660581/2000000000) (101464699/2500000000) hM hS19 (by norm_num)
  have e2 := imul_nn (3877396947/625000000) (85358439569/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-42283300017/10000000000) (-10270949947/2500000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (1938174823/1000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (44680498577/10000000000) := iadd (1938174823/1000000000) (44680498577/10000000000) (iadd (61665048247/10000000000) (17152859673/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5701551071/5000000000) (1311050539/1250000000) hT hS19 (by norm_num)
  have f2 := imul_py (-3038074471/10000000000) (-543772923/2500000000) hM hI19 (by norm_num)
  have f3 := icmul (2556166349/5000000000) (6872705403/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-16100715853/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (1682829217/2000000000) := isub (-16100715853/10000000000) (1682829217/2000000000) (isub (-184560209/200000000) (13526478783/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (523683303/5000000000) (1095332197/10000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (3717319627/10000000000) (1000420897/2000000000) hT hi19 (by norm_num)
  have hY := iadd (4764686233/10000000000) (3048718341/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7693676371/2500000000) (-29873176171/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-178034721/10000000000) (-2606617/200000000) hM hi19 (by norm_num)
  have hYI := isub (-15322187317/5000000000) (-593902829/200000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1914843294621/10000000000) (-955560345649/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (269832611/1250000000) (4321441651/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (413242630799/10000000000) (426136281643/10000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (58083119/10000000000) (78157883/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (206650356959/5000000000) (426292597409/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-961709547/10000000000) (-466768377/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-17315991917/2500000000) (-25711275789/5000000000) hw hi19 (by norm_num)
  have hZI := isub (50460842031/10000000000) (68797199291/10000000000) g3 g4 (by norm_num)
  have hPR2 : (9072876159/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (11041964959/2500000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-515912823/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (4807615101/2000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9072876159/5000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 19 σ t (65/128) (33/64) (28321/2048) (3761431/16777216) (9072876159/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (28321/2048) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28321/2048) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp176 rp177 h1 h2
  have hx2r : (9815310650305917747/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (9815310650305917747/1024000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462463/1048576) (3472065/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1693/512) (4801/1048576) (by norm_num) hx2
  have hc2r : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232059843/1250000000) := cos_encl2 _ (1693/512) (isub (-9871627357/10000000000) (-1232059843/1250000000) (imul_py (-2466026187/2500000000) (-9864001353/10000000000) pt233.1 hd2.1 (by norm_num)) (imul_nx (-7522609/10000000000) (7522609/10000000000) pt233.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399453897/2500000000) := sin_encl2 _ (1693/512) (iadd (-1688160203/10000000000) (-399453897/2500000000) (imul_py (-1642996507/10000000000) (-410744821/2500000000) pt233.2 hd2.1 (by norm_num)) (imul_nx (-2822731/625000000) (2822731/625000000) pt233.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232059843/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-399453897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1745074073/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1732985411/2500000000) := imul_px (-1745074073/2500000000) (-1732985411/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1193709809/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1123724273/10000000000) := imul_px (-1193709809/10000000000) (-1123724273/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (754925927/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (767014589/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1193709809/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1123724273/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp179 rp180 h1 h2
  have hx3r : (15556899313671574069/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (15556899313671574069/1024000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688367/262144) (692241/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5393/2048) (1937/262144) (by norm_num) hx3
  have hc3r : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2174892751/2500000000) := cos_encl2 _ (5393/2048) (isub (-8771732577/10000000000) (-2174892751/2500000000) (imul_py (-8735771031/10000000000) (-174710651/200000000) pt234.1 hd3.1 (by norm_num)) (imul_px (-17980773/5000000000) (17980773/5000000000) pt234.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (38526617/78125000) := sin_encl2 _ (5393/2048) (iadd (4802175689/10000000000) (38526617/78125000) (imul_nn (4866724901/10000000000) (1216714441/2500000000) pt234.2 hd3.1 (by norm_num)) (imul_nx (-16137303/2500000000) (16137303/2500000000) pt234.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2174892751/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (38526617/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5064363643/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4979773701/10000000000) := imul_px (-5064363643/10000000000) (-4979773701/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (549768447/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (355893747/1250000000) := imul_nn (549768447/2000000000) (355893747/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-408931987/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-382343069/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (777566213/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1723425703/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp182 rp183 h1 h2
  have hx4r : (19630621300625004759/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (19630621300625004759/1024000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (336491/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/512) (9621/1048576) (by norm_num) hx4
  have hc4r : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186238619/1250000000) := cos_encl2 _ (169/512) (isub (1886006667/2000000000) (1186238619/1250000000) (imul_nn (9459772039/10000000000) (1182521281/1250000000) pt235.1 hd4.1 (by norm_num)) (imul_px (-1858669/625000000) (1858669/625000000) pt235.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831992319/2500000000) := sin_encl2 _ (169/512) (iadd (394279129/1250000000) (831992319/2500000000) (imul_nn (1620516469/5000000000) (324116937/1000000000) pt235.2 hd4.1 (by norm_num)) (imul_px (-43399953/5000000000) (43399953/5000000000) pt235.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1186238619/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (831992319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4664225431/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (593119451/1250000000) := imul_nn (4664225431/10000000000) (593119451/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (48753983/312500000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (332797007/2000000000) := imul_nn (48753983/312500000) (332797007/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (327445687/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2833240263/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1557629941/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1693705369/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp185 rp186 h1 h2
  have hx5r : (45580891118019722607/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (45580891118019722607/2048000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786111/524288) (1797377/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6999/2048) (5633/524288) (by norm_num) hx5
  have hc5r : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592014943/10000000000) := cos_encl2 _ (6999/2048) (isub (-4825552201/5000000000) (-9592014943/10000000000) (imul_py (-9621837349/10000000000) (-2405320499/2500000000) pt236.1 hd5.1 (by norm_num)) (imul_nx (-29267053/10000000000) (29267053/10000000000) pt236.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2620477697/10000000000) := sin_encl2 _ (6999/2048) (iadd (-282739079/1000000000) (-2620477697/10000000000) (imul_py (-340501607/1250000000) (-2723855631/10000000000) pt236.2 hd5.1 (by norm_num)) (imul_nx (-51688967/5000000000) (51688967/5000000000) pt236.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592014943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2620477697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-172644271/400000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-847215747/2000000000) := imul_px (-172644271/400000000) (-847215747/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-316112023/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-578634933/5000000000) := imul_px (-316112023/2500000000) (-578634933/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1696541279/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-175354809/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (185081179/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (278767609/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp188 rp189 h1 h2
  have hx6r : (50744419927981293841/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (50744419927981293841/2048000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1553987/262144) (1560253/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12165/2048) (3133/262144) (by norm_num) hx6
  have hc6r : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728450451/5000000000) := cos_encl2 _ (12165/2048) (isub (9375784733/10000000000) (4728450451/5000000000) (imul_nn (4708003277/5000000000) (9416679081/10000000000) pt237.1 hd6.1 (by norm_num)) (imul_nx (-40221821/10000000000) (40221821/10000000000) pt237.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-406581507/1250000000) := sin_encl2 _ (12165/2048) (iadd (-1738989143/5000000000) (-406581507/1250000000) (imul_py (-3365435349/10000000000) (-3365194993/10000000000) pt237.2 hd6.1 (by norm_num)) (imul_px (-112542937/10000000000) (112542937/10000000000) pt237.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4728450451/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-406581507/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3774439923/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (772152979/2000000000) := imul_nn (3774439923/10000000000) (772152979/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-354969789/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1309430637/10000000000) := imul_px (-354969789/2500000000) (-1309430637/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (519474661/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2457926423/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (215466317/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (184142047/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp191 rp192 h1 h2
  have hx7r : (55110121331369067659/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (55110121331369067659/2048000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1862789/1048576) (1890171/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3665/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2042498379/10000000000) := cos_encl2 _ (3665/2048) (isub (-1148797613/5000000000) (-2042498379/10000000000) (imul_py (-1085069647/5000000000) (-2169954311/10000000000) pt238.1 hd7.1 (by norm_num)) (imul_px (-31863983/2500000000) (31863983/2500000000) pt238.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (195800401/200000000) := sin_encl2 _ (3665/2048) (iadd (2433129503/2500000000) (195800401/200000000) (imul_nn (976085299/1000000000) (610105317/625000000) pt238.2 hd7.1 (by norm_num)) (imul_nx (-14167489/5000000000) (14167489/5000000000) pt238.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2042498379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (195800401/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-868409697/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-95043021/1250000000) := imul_px (-868409697/10000000000) (-95043021/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (3623044889/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (231267573/625000000) := imul_nn (3623044889/10000000000) (231267573/625000000) hp7 hs7 (by norm_num)
  have hS7 : (1209488947/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (339516451/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4053977523/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4620991403/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp194 rp195 h1 h2
  have hx8r : (58891863901888155221/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (58891863901888155221/2048000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3798955/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (931/256) (14421/1048576) (by norm_num) hx8
  have hc8r : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8732909819/10000000000) := cos_encl2 _ (931/256) (isub (-8864434097/10000000000) (-8732909819/10000000000) (imul_py (-8799088031/10000000000) (-1759651177/2000000000) pt239.1 hd8.1 (by norm_num)) (imul_nx (-32673033/5000000000) (32673033/5000000000) pt239.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185198537/400000000) := sin_encl2 _ (931/256) (iadd (-4872439391/10000000000) (-185198537/400000000) (imul_py (-1187856521/2500000000) (-1187744183/2500000000) pt239.2 hd8.1 (by norm_num)) (imul_nx (-121013307/10000000000) (121013307/10000000000) pt239.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8732909819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185198537/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1567025999/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3037794427/10000000000) := imul_px (-1567025999/5000000000) (-3037794427/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-430667041/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-402640053/2500000000) := imul_px (-430667041/2500000000) (-402640053/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-1924563051/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-335053043/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2331309359/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3010431191/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp197 rp198 h1 h2
  have hx9r : (15556899313678144541/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (15556899313678144541/512000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5506519/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10785/2048) (15401/1048576) (by norm_num) hx9
  have hc9r : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1345878657/2500000000) := cos_encl2 _ (10785/2048) (isub (5133091259/10000000000) (1345878657/2500000000) (imul_nn (2629009671/5000000000) (1051717309/2000000000) pt240.1 hd9.1 (by norm_num)) (imul_nx (-124928083/10000000000) (124928083/10000000000) pt240.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4213783281/5000000000) := sin_encl2 _ (10785/2048) (iadd (-2145738847/2500000000) (-4213783281/5000000000) (imul_py (-8505719697/10000000000) (-8504802253/10000000000) pt240.2 hd9.1 (by norm_num)) (imul_px (-77235691/10000000000) (77235691/10000000000) pt240.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1345878657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4213783281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1681909111/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (448626433/2500000000) := imul_nn (1681909111/10000000000) (448626433/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1430493247/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-552275433/2000000000) := imul_px (-1430493247/5000000000) (-552275433/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-12132697/500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (11357339/250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-105935427/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (124527013/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp200 rp201 h1 h2
  have hx10r : (6521151241865786831/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (6521151241865786831/204800000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13947/32768) (14949/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (903/2048) (501/32768) (by norm_num) hx10
  have hc10r : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108852977/10000000000) := cos_encl2 _ (903/2048) (isub (2244323913/2500000000) (9108852977/10000000000) (imul_nn (9042545799/10000000000) (904360283/1000000000) pt241.1 hd10.1 (by norm_num)) (imul_px (-65250147/10000000000) (65250147/10000000000) pt241.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (440596861/1000000000) := sin_encl2 _ (903/2048) (iadd (12902903/31250000) (440596861/1000000000) (imul_nn (4267199377/10000000000) (4267698193/10000000000) pt241.2 hd10.1 (by norm_num)) (imul_px (-138270417/10000000000) (138270417/10000000000) pt241.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9108852977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (440596861/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2788256909/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1440236783/5000000000) := imul_nn (2788256909/10000000000) (1440236783/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (641201713/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (696645129/5000000000) := imul_nn (641201713/5000000000) (696645129/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (2545602969/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1667383563/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (752726291/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (410586071/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp203 rp204 h1 h2
  have hx11r : (33955396010448064157/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (33955396010448064157/1024000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1827977/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3603/2048) (16759/1048576) (by norm_num) hx11
  have hc11r : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-429108809/2500000000) := cos_encl2 _ (3603/2048) (isub (-2030666051/10000000000) (-429108809/2500000000) (imul_py (-1873670299/10000000000) (-468357747/2500000000) pt242.1 hd11.1 (by norm_num)) (imul_px (-19624469/1250000000) (19624469/1250000000) pt242.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2463211483/2500000000) := sin_encl2 _ (3603/2048) (iadd (305990593/312500000) (2463211483/2500000000) (imul_nn (306926411/312500000) (2455724939/2500000000) pt242.2 hd11.1 (by norm_num)) (imul_nx (-467909/156250000) (467909/156250000) pt242.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-429108809/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2463211483/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-6122691/100000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-507919559/10000000000) := imul_px (-6122691/100000000) (-507919559/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1448757089/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2970746027/10000000000) := imul_nn (1448757089/5000000000) (2970746027/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1933333869/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2826847567/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3650240469/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4613090311/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp206 rp207 h1 h2
  have hx12r : (70375041228619411223/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (70375041228619411223/2048000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1545015/524288) (1562313/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6069/2048) (8649/524288) (by norm_num) hx12
  have hc12r : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811036063/10000000000) := cos_encl2 _ (6069/2048) (isub (-987086309/1000000000) (-9811036063/10000000000) (imul_py (-9841619151/10000000000) (-4920140001/5000000000) pt243.1 hd12.1 (by norm_num)) (imul_px (-29243939/10000000000) (29243939/10000000000) pt243.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1935072783/10000000000) := sin_encl2 _ (6069/2048) (iadd (161012391/1000000000) (1935072783/10000000000) (imul_nn (1772477739/10000000000) (886359477/5000000000) pt243.2 hd12.1 (by norm_num)) (imul_nx (-162353829/10000000000) (162353829/10000000000) pt243.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9811036063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1935072783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-569894889/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-694437063/2500000000) := imul_px (-569894889/2000000000) (-694437063/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (455866113/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (558607733/10000000000) := imul_nn (455866113/10000000000) (558607733/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-28629393/312500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (9819863/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2053053291/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1292924511/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp209 rp210 h1 h2
  have hx13r : (72641930752641624279/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (72641930752641624279/2048000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2125339/524288) (2143205/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8337/2048) (8933/524288) (by norm_num) hx13
  have hc13r : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-584731499/1000000000) := cos_encl2 _ (8337/2048) (isub (-3060593913/5000000000) (-584731499/1000000000) (imul_py (-1196937151/2000000000) (-5983817061/10000000000) pt244.1 hd13.1 (by norm_num)) (imul_nx (-136502071/10000000000) (136502071/10000000000) pt244.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3954165393/5000000000) := sin_encl2 _ (8337/2048) (iadd (-4056715979/5000000000) (-3954165393/5000000000) (imul_py (-1602292563/2000000000) (-8010299929/10000000000) pt244.2 hd13.1 (by norm_num)) (imul_nx (-101969143/10000000000) (101969143/10000000000) pt244.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-584731499/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3954165393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-339542591/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1589578231/10000000000) := imul_px (-339542591/2000000000) (-1589578231/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2250262357/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2149860317/10000000000) := imul_px (-2250262357/10000000000) (-2149860317/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2613853531/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-385119729/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (74233769/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3021837727/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp212 rp213 h1 h2
  have hx14r : (934259282900089459/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2337874911873708653/64000000000000000) := imul_nn (934259282900089459/25600000000000000) (2337874911873708653/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2662635/524288) (2681109/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10437/2048) (9237/524288) (by norm_num) hx14
  have hc14r : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (244240857/625000000) := cos_encl2 _ (10437/2048) (isub (3580544299/10000000000) (244240857/625000000) (imul_nn (233994277/625000000) (3744489579/10000000000) pt245.1 hd14.1 (by norm_num)) (imul_nx (-163364133/10000000000) (163364133/10000000000) pt245.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9205065099/10000000000) := sin_encl2 _ (10437/2048) (iadd (-291826449/312500000) (-9205065099/10000000000) (imul_py (-9272475279/10000000000) (-2317759047/2500000000) pt245.2 hd14.1 (by norm_num)) (imul_px (-65971089/10000000000) (65971089/10000000000) pt245.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (244240857/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9205065099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (937412289/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1305523/12500000) := imul_nn (937412289/10000000000) (1305523/12500000) hp14 hc14 (by norm_num)
  have hi14 : (-2495806119/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2409952349/10000000000) := imul_px (-2495806119/10000000000) (-2409952349/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-838220621/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-124015129/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-319980947/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (305942689/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp215 rp216 h1 h2
  have hx15r : (76694689745389095991/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74968561621944133/2000000000000000) := imul_nn (76694689745389095991/2048000000000000000) (74968561621944133/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3162623/524288) (3181569/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12391/2048) (9473/524288) (by norm_num) hx15
  have hc15r : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442932427/2500000000) := cos_encl2 _ (12391/2048) (isub (9686740743/10000000000) (2442932427/2500000000) (imul_nn (9728441099/10000000000) (1216253669/1250000000) pt246.1 hd15.1 (by norm_num)) (imul_nx (-10425089/2500000000) (10425089/2500000000) pt246.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131745437/10000000000) := sin_encl2 _ (12391/2048) (iadd (-248373261/1000000000) (-2131745437/10000000000) (imul_py (-576981847/2500000000) (-2307550659/10000000000) pt246.2 hd15.1 (by norm_num)) (imul_px (-87902611/5000000000) (87902611/5000000000) pt246.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2442932427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2131745437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2448745007/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (315381399/1250000000) := imul_nn (2448745007/10000000000) (315381399/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-320648683/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-53889137/1000000000) := imul_px (-320648683/5000000000) (-53889137/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (154460753/2000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (506747669/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-64062963/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (9124251/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp218 rp219 h1 h2
  have hx16r : (39261242601263122141/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4912334068629917703/128000000000000000) := imul_nn (39261242601263122141/1024000000000000000) (4912334068629917703/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (336491/524288) (355733/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (169/256) (9621/524288) (by norm_num) hx16
  have hc16r : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8011497503/10000000000) := cos_encl2 _ (169/256) (isub (7785100977/10000000000) (8011497503/10000000000) (imul_nn (493602141/625000000) (30855329/39062500) pt247.1 hd16.1 (by norm_num)) (imul_px (-112533279/10000000000) (112533279/10000000000) pt247.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6277353551/10000000000) := sin_encl2 _ (169/256) (iadd (5986419537/10000000000) (6277353551/10000000000) (imul_nn (153284257/250000000) (766550351/1250000000) pt247.2 hd16.1 (by norm_num)) (imul_px (-144950743/10000000000) (144950743/10000000000) pt247.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8011497503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6277353551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1904569319/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (2002875331/10000000000) := imul_nn (1904569319/10000000000) (2002875331/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1464534759/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1569339137/10000000000) := imul_nn (1464534759/10000000000) (1569339137/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (669218271/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4029866007/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (183275499/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (328466629/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp221 rp222 h1 h2
  have hx17r : (20059858779247367899/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20078982969332745657/512000000000000000) := imul_nn (20059858779247367899/512000000000000000) (20078982969332745657/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (776101/524288) (795739/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1535/1024) (9819/524288) (by norm_num) hx17
  have hc17r : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (903913231/10000000000) := cos_encl2 _ (1535/1024) (isub (106037337/2000000000) (903913231/10000000000) (imul_nn (179246769/2500000000) (17927821/250000000) pt248.1 hd17.1 (by norm_num)) (imul_px (-186800391/10000000000) (186800391/10000000000) pt248.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987684591/10000000000) := sin_encl2 _ (1535/1024) (iadd (9959074819/10000000000) (9987684591/10000000000) (imul_nn (9972505093/10000000000) (9974254317/10000000000) pt248.2 hd17.1 (by norm_num)) (imul_px (-6715137/5000000000) (6715137/5000000000) pt248.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (903913231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9987684591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (125774103/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (54807823/2500000000) := imul_nn (125774103/10000000000) (54807823/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (2362552169/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2422370773/10000000000) := imul_nn (2362552169/10000000000) (2422370773/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2802647187/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4249097299/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (636456917/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2032351959/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp224 rp225 h1 h2
  have hx18r : (10232277319418829863/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1024203232410823211/25600000000000000) := imul_nn (10232277319418829863/256000000000000000) (1024203232410823211/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2380547/1048576) (2420989/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4689/2048) (20221/1048576) (by norm_num) hx18
  have hc18r : (-6729615877/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3219057423/5000000000) := cos_encl2 _ (4689/2048) (isub (-6729615877/10000000000) (-3219057423/5000000000) (imul_py (-263379101/400000000) (-3291626599/5000000000) pt249.1 hd18.1 (by norm_num)) (imul_px (-9071147/625000000) (9071147/625000000) pt249.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (29591553/40000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3826620547/5000000000) := sin_encl2 _ (4689/2048) (iadd (29591553/40000000) (3826620547/5000000000) (imul_nn (150497299/200000000) (3763132197/5000000000) pt249.2 hd18.1 (by norm_num)) (imul_nx (-1269767/100000000) (1269767/100000000) pt249.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6729615877/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3219057423/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (29591553/40000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3826620547/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1586186583/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-185449387/1250000000) := imul_px (-1586186583/10000000000) (-185449387/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (170476467/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1803887259/10000000000) := imul_nn (170476467/1000000000) (1803887259/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (304115151/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2765502203/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2125296169/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5868591177/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp227 rp228 h1 h2
  have hx19r : (83389456328946097179/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2608404880669863779/64000000000000000) := imul_nn (83389456328946097179/2048000000000000000) (2608404880669863779/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1582287/524288) (1602865/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6221/2048) (10289/524288) (by norm_num) hx19
  have hc19r : (-9966345871/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396947469/400000000) := cos_encl2 _ (6221/2048) (isub (-9966345871/10000000000) (-396947469/400000000) (imul_py (-62162337/62500000) (-2486014669/2500000000) pt250.1 hd19.1 (by norm_num)) (imul_px (-20371951/10000000000) (20371951/10000000000) pt250.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (842689731/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1233263339/10000000000) := sin_encl2 _ (6221/2048) (iadd (842689731/10000000000) (1233263339/10000000000) (imul_nn (518938293/5000000000) (259519121/2500000000) pt250.2 hd19.1 (by norm_num)) (imul_nx (-39037371/2000000000) (39037371/2000000000) pt250.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9966345871/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-396947469/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (842689731/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (1233263339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-8931399/39062500) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2224875287/10000000000) := imul_px (-8931399/39062500) (-2224875287/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (9446487/500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (282930211/10000000000) := imul_nn (9446487/500000000) (282930211/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-53498877/500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (135156729/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2219761039/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1537880347/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp252 rp253 h1 h2
  have hx20r : (84842133719295900729/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (21230754622683484169/512000000000000000) := imul_nn (84842133719295900729/2048000000000000000) (21230754622683484169/512000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (244299/65536) (246901/65536) hx20r (by norm_num)
  have hd20 := dtrig _ (7675/2048) (1301/65536) (by norm_num) hx20
  have hc20r : (-8332589759/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-506552319/625000000) := cos_encl2 _ (7675/2048) (isub (-8332589759/10000000000) (-506552319/625000000) (imul_py (-8219523239/10000000000) (-1027237953/1250000000) pt251.1 hd20.1 (by norm_num)) (imul_nx (-2826663/250000000) (2826663/250000000) pt251.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-585873437/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2765634661/5000000000) := sin_encl2 _ (7675/2048) (iadd (-585873437/1000000000) (-2765634661/5000000000) (imul_py (-5695562987/10000000000) (-1138888141/2000000000) pt251.2 hd20.1 (by norm_num)) (imul_nx (-163171383/10000000000) (163171383/10000000000) pt251.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-8332589759/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-506552319/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-585873437/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2765634661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1863224933/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1770372761/10000000000) := imul_px (-1863224933/10000000000) (-1770372761/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1310053689/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-120821781/1000000000) := imul_px (-1310053689/10000000000) (-120821781/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2933202473/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-245949169/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (3129468389/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2471651789/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp255 rp256 h1 h2
  have hx21r : (86223919958738384401/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (134853315725951599/3200000000000000) := imul_nn (86223919958738384401/2048000000000000000) (134853315725951599/3200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4616009/1048576) (4658359/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9057/2048) (21175/1048576) (by norm_num) hx21
  have hc21r : (-305327531/1000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-666419651/2500000000) := cos_encl2 _ (9057/2048) (isub (-305327531/1000000000) (-666419651/2500000000) (imul_py (-2859768511/10000000000) (-2859185403/10000000000) pt254.1 hd21.1 (by norm_num)) (imul_nx (-193506799/10000000000) (193506799/10000000000) pt254.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-75313403/78125000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9522661101/10000000000) := sin_encl2 _ (9057/2048) (iadd (-75313403/78125000) (-9522661101/10000000000) (imul_py (-1916473053/2000000000) (-479020571/500000000) pt254.2 hd21.1 (by norm_num)) (imul_nx (-57750319/10000000000) (57750319/10000000000) pt254.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-305327531/1000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-666419651/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-75313403/78125000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9522661101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-666279719/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-568025647/10000000000) := imul_px (-666279719/10000000000) (-568025647/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1051823509/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-405834051/2000000000) := imul_px (-1051823509/5000000000) (-405834051/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-224967637/625000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-449442873/2500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (1025821371/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (2914133323/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp258 rp259 h1 h2
  have hx22r : (87541413321534160733/2048000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (21906217866956742531/512000000000000000) := imul_nn (87541413321534160733/2048000000000000000) (21906217866956742531/512000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5290441/1048576) (5333559/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (10375/2048) (21559/1048576) (by norm_num) hx22
  have hc22r : (3268487731/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (146199781/400000000) := cos_encl2 _ (10375/2048) (isub (3268487731/10000000000) (146199781/400000000) (imul_nn (216335953/625000000) (27047711/78125000) pt257.1 hd22.1 (by norm_num)) (imul_nx (-192887517/10000000000) (192887517/10000000000) pt257.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-4726374837/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9308403089/10000000000) := sin_encl2 _ (10375/2048) (iadd (-4726374837/5000000000) (-9308403089/10000000000) (imul_py (-9381567837/10000000000) (-4689792463/5000000000) pt257.2 hd22.1 (by norm_num)) (imul_px (-71181837/10000000000) (71181837/10000000000) pt257.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3268487731/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (146199781/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-4726374837/5000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-9308403089/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (680217173/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (779248003/10000000000) := imul_nn (680217173/10000000000) (779248003/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-503833607/2500000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-968603243/5000000000) := imul_px (-503833607/2500000000) (-968603243/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-2919265019/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-1018523489/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-989513057/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (976926837/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (501304529/10000000000) (145963251/1000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-13696638741/10000000000) (338060571/250000000) hT hI22 (by norm_num)
  have e3 := icmul (7482388903/5000000000) (8571728033/5000000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (884721797/5000000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (4015688927/1250000000) := iadd (884721797/5000000000) (4015688927/1250000000) (iadd (-3298833553/2500000000) (299641107/200000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-20203936709/5000000000) (-14084767447/10000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (-488463419/10000000000) (494756529/10000000000) hM hI22 (by norm_num)
  have f3 := icmul (-5542169677/1250000000) (-10654635673/2500000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (343182549/2000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (7685263347/2500000000) := isub (343182549/2000000000) (7685263347/2500000000) (isub (-40902629947/10000000000) (-3399076007/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-194812001/5000000000) (-334794389/10000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-6973962447/2500000000) (-1339443967/500000000) hT hi22 (by norm_num)
  have hY := iadd (-2828547379/1000000000) (-27123673729/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1175807529/1250000000) (10786192573/10000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (953468817/10000000000) (503833607/5000000000) hM hi22 (by norm_num)
  have hYI := isub (4199396509/5000000000) (2458180939/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-479623117447/2500000000) (-1914766390323/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (1081390381/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-74749071293/5000000000) (-65122849049/5000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-435872653/10000000000) (0) hwi hi22 (by norm_num)
  have hZ := iadd (-149934015239/10000000000) (-65122849049/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (168534259/10000000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (7418595741/200000000) (386640392423/10000000000) hw hi22 (by norm_num)
  have hZI := isub (-386640392423/10000000000) (-370761252791/10000000000) g3 g4 (by norm_num)
  have hPR2 : (7381674291/5000000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (22887446697/5000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-2332498037/5000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (5027451639/2000000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7381674291/5000000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 22 σ t (1/2) (65/128) (7087/512) (3576917/16777216) (7381674291/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28321/2048) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28321/2048) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9815310650305917747/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (9815310650305917747/1024000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462463/1048576) (3472065/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1693/512) (4801/1048576) (by norm_num) hx2
  have hc2r : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232059843/1250000000) := cos_encl2 _ (1693/512) (isub (-9871627357/10000000000) (-1232059843/1250000000) (imul_py (-2466026187/2500000000) (-9864001353/10000000000) pt233.1 hd2.1 (by norm_num)) (imul_nx (-7522609/10000000000) (7522609/10000000000) pt233.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399453897/2500000000) := sin_encl2 _ (1693/512) (iadd (-1688160203/10000000000) (-399453897/2500000000) (imul_py (-1642996507/10000000000) (-410744821/2500000000) pt233.2 hd2.1 (by norm_num)) (imul_nx (-2822731/625000000) (2822731/625000000) pt233.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232059843/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-399453897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6942598423/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1378901097/2000000000) := imul_px (-6942598423/10000000000) (-1378901097/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-593631523/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-558827783/5000000000) := imul_px (-593631523/5000000000) (-558827783/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3057401577/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (621098903/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-593631523/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-558827783/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15556899313671574069/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (15556899313671574069/1024000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688367/262144) (692241/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5393/2048) (1937/262144) (by norm_num) hx3
  have hc3r : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2174892751/2500000000) := cos_encl2 _ (5393/2048) (isub (-8771732577/10000000000) (-2174892751/2500000000) (imul_py (-8735771031/10000000000) (-174710651/200000000) pt234.1 hd3.1 (by norm_num)) (imul_px (-17980773/5000000000) (17980773/5000000000) pt234.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (38526617/78125000) := sin_encl2 _ (5393/2048) (iadd (4802175689/10000000000) (38526617/78125000) (imul_nn (4866724901/10000000000) (1216714441/2500000000) pt234.2 hd3.1 (by norm_num)) (imul_nx (-16137303/2500000000) (16137303/2500000000) pt234.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2174892751/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (38526617/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1004216551/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-308575967/625000000) := imul_px (-1004216551/2000000000) (-308575967/625000000) hp3 hc3 (by norm_num)
  have hi3 : (170334377/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2822817763/10000000000) := imul_nn (170334377/625000000) (2822817763/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-981840589/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1831720957/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (769043493/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1705162197/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19630621300625004759/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (19630621300625004759/1024000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (336491/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/512) (9621/1048576) (by norm_num) hx4
  have hc4r : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186238619/1250000000) := cos_encl2 _ (169/512) (isub (1886006667/2000000000) (1186238619/1250000000) (imul_nn (9459772039/10000000000) (1182521281/1250000000) pt235.1 hd4.1 (by norm_num)) (imul_px (-1858669/625000000) (1858669/625000000) pt235.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831992319/2500000000) := sin_encl2 _ (169/512) (iadd (394279129/1250000000) (831992319/2500000000) (imul_nn (1620516469/5000000000) (324116937/1000000000) pt235.2 hd4.1 (by norm_num)) (imul_px (-43399953/5000000000) (43399953/5000000000) pt235.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1186238619/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (831992319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2306991109/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1173460893/2500000000) := imul_nn (2306991109/5000000000) (1173460893/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (192915213/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (205757601/1250000000) := imul_nn (192915213/1250000000) (205757601/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (33128763/125000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (572424523/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (308140869/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (670244601/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45580891118019722607/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (45580891118019722607/2048000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786111/524288) (1797377/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6999/2048) (5633/524288) (by norm_num) hx5
  have hc5r : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592014943/10000000000) := cos_encl2 _ (6999/2048) (isub (-4825552201/5000000000) (-9592014943/10000000000) (imul_py (-9621837349/10000000000) (-2405320499/2500000000) pt236.1 hd5.1 (by norm_num)) (imul_nx (-29267053/10000000000) (29267053/10000000000) pt236.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2620477697/10000000000) := sin_encl2 _ (6999/2048) (iadd (-282739079/1000000000) (-2620477697/10000000000) (imul_py (-340501607/1250000000) (-2723855631/10000000000) pt236.2 hd5.1 (by norm_num)) (imul_nx (-51688967/5000000000) (51688967/5000000000) pt236.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592014943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2620477697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2131088513/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4183148669/10000000000) := imul_px (-2131088513/5000000000) (-4183148669/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-249729763/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1142809707/10000000000) := imul_px (-249729763/2000000000) (-1142809707/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-805937993/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-660513027/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (14662079/80000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1104206649/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50744419927981293841/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (50744419927981293841/2048000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1553987/262144) (1560253/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12165/2048) (3133/262144) (by norm_num) hx6
  have hc6r : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728450451/5000000000) := cos_encl2 _ (12165/2048) (isub (9375784733/10000000000) (4728450451/5000000000) (imul_nn (4708003277/5000000000) (9416679081/10000000000) pt237.1 hd6.1 (by norm_num)) (imul_nx (-40221821/10000000000) (40221821/10000000000) pt237.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-406581507/1250000000) := sin_encl2 _ (12165/2048) (iadd (-1738989143/5000000000) (-406581507/1250000000) (imul_py (-3365435349/10000000000) (-3365194993/10000000000) pt237.2 hd6.1 (by norm_num)) (imul_px (-112542937/10000000000) (112542937/10000000000) pt237.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4728450451/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-406581507/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (9304933/25000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3807097941/10000000000) := imul_nn (9304933/25000000) (3807097941/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-700070991/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-645614427/5000000000) := imul_px (-700070991/5000000000) (-645614427/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1055048607/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2486071887/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (432617893/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (229296111/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55110121331369067659/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (55110121331369067659/2048000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1862789/1048576) (1890171/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3665/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2042498379/10000000000) := cos_encl2 _ (3665/2048) (isub (-1148797613/5000000000) (-2042498379/10000000000) (imul_py (-1085069647/5000000000) (-2169954311/10000000000) pt238.1 hd7.1 (by norm_num)) (imul_px (-31863983/2500000000) (31863983/2500000000) pt238.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (195800401/200000000) := sin_encl2 _ (3665/2048) (iadd (2433129503/2500000000) (195800401/200000000) (imul_nn (976085299/1000000000) (610105317/625000000) pt238.2 hd7.1 (by norm_num)) (imul_nx (-14167489/5000000000) (14167489/5000000000) pt238.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2042498379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (195800401/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-855307671/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-93609063/1250000000) := imul_px (-855307671/10000000000) (-93609063/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (1784191169/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1822226811/5000000000) := imul_nn (1784191169/5000000000) (1822226811/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1254789543/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1737199383/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4001000231/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2280819033/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58891863901888155221/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (58891863901888155221/2048000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3798955/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (931/256) (14421/1048576) (by norm_num) hx8
  have hc8r : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8732909819/10000000000) := cos_encl2 _ (931/256) (isub (-8864434097/10000000000) (-8732909819/10000000000) (imul_py (-8799088031/10000000000) (-1759651177/2000000000) pt239.1 hd8.1 (by norm_num)) (imul_nx (-32673033/5000000000) (32673033/5000000000) pt239.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185198537/400000000) := sin_encl2 _ (931/256) (iadd (-4872439391/10000000000) (-185198537/400000000) (imul_py (-1187856521/2500000000) (-1187744183/2500000000) pt239.2 hd8.1 (by norm_num)) (imul_nx (-121013307/10000000000) (121013307/10000000000) pt239.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8732909819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185198537/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-308354857/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1494421229/5000000000) := imul_px (-308354857/1000000000) (-1494421229/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1694908367/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1584607141/10000000000) := imul_px (-1694908367/10000000000) (-1584607141/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1828759027/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-50065723/400000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (288261483/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (119081237/400000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15556899313678144541/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (15556899313678144541/512000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5506519/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10785/2048) (15401/1048576) (by norm_num) hx9
  have hc9r : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1345878657/2500000000) := cos_encl2 _ (10785/2048) (isub (5133091259/10000000000) (1345878657/2500000000) (imul_nn (2629009671/5000000000) (1051717309/2000000000) pt240.1 hd9.1 (by norm_num)) (imul_nx (-124928083/10000000000) (124928083/10000000000) pt240.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4213783281/5000000000) := sin_encl2 _ (10785/2048) (iadd (-2145738847/2500000000) (-4213783281/5000000000) (imul_py (-8505719697/10000000000) (-8504802253/10000000000) pt240.2 hd9.1 (by norm_num)) (imul_px (-77235691/10000000000) (77235691/10000000000) pt240.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1345878657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4213783281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (826642083/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1763964459/10000000000) := imul_nn (826642083/5000000000) (1763964459/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-70307361/250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2714380411/10000000000) := imul_px (-70307361/250000000) (-2714380411/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-175474861/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (64040173/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-31637661/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (131325257/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6521151241865786831/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (6521151241865786831/204800000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13947/32768) (14949/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (903/2048) (501/32768) (by norm_num) hx10
  have hc10r : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108852977/10000000000) := cos_encl2 _ (903/2048) (isub (2244323913/2500000000) (9108852977/10000000000) (imul_nn (9042545799/10000000000) (904360283/1000000000) pt241.1 hd10.1 (by norm_num)) (imul_px (-65250147/10000000000) (65250147/10000000000) pt241.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (440596861/1000000000) := sin_encl2 _ (903/2048) (iadd (12902903/31250000) (440596861/1000000000) (imul_nn (4267199377/10000000000) (4267698193/10000000000) pt241.2 hd10.1 (by norm_num)) (imul_px (-138270417/10000000000) (138270417/10000000000) pt241.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9108852977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (440596861/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2738547721/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1414559997/5000000000) := imul_nn (2738547721/10000000000) (1414559997/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1259540671/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1368450443/10000000000) := imul_nn (1259540671/10000000000) (1368450443/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (128153643/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1670720689/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (150667619/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1631100957/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33955396010448064157/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (33955396010448064157/1024000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1827977/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3603/2048) (16759/1048576) (by norm_num) hx11
  have hc11r : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-429108809/2500000000) := cos_encl2 _ (3603/2048) (isub (-2030666051/10000000000) (-429108809/2500000000) (imul_py (-1873670299/10000000000) (-468357747/2500000000) pt242.1 hd11.1 (by norm_num)) (imul_px (-19624469/1250000000) (19624469/1250000000) pt242.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2463211483/2500000000) := sin_encl2 _ (3603/2048) (iadd (305990593/312500000) (2463211483/2500000000) (imul_nn (306926411/312500000) (2455724939/2500000000) pt242.2 hd11.1 (by norm_num)) (imul_nx (-467909/156250000) (467909/156250000) pt242.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-429108809/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2463211483/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-150226473/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-498493047/10000000000) := imul_px (-150226473/2500000000) (-498493047/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (113749561/400000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2915611439/10000000000) := imul_nn (113749561/400000000) (2915611439/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (245270871/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2842948331/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (5620433/15625000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1136678099/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70375041228619411223/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (70375041228619411223/2048000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1545015/524288) (1562313/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6069/2048) (8649/524288) (by norm_num) hx12
  have hc12r : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811036063/10000000000) := cos_encl2 _ (6069/2048) (isub (-987086309/1000000000) (-9811036063/10000000000) (imul_py (-9841619151/10000000000) (-4920140001/5000000000) pt243.1 hd12.1 (by norm_num)) (imul_px (-29243939/10000000000) (29243939/10000000000) pt243.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1935072783/10000000000) := sin_encl2 _ (6069/2048) (iadd (161012391/1000000000) (1935072783/10000000000) (imul_nn (1772477739/10000000000) (886359477/5000000000) pt243.2 hd12.1 (by norm_num)) (imul_nx (-162353829/10000000000) (162353829/10000000000) pt243.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9811036063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1935072783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2794689713/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-544868583/2000000000) := imul_px (-2794689713/10000000000) (-544868583/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (223550787/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (136966949/2500000000) := imul_nn (223550787/5000000000) (136966949/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-166504549/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (14825677/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2022089347/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (159205631/312500000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72641930752641624279/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (72641930752641624279/2048000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2125339/524288) (2143205/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8337/2048) (8933/524288) (by norm_num) hx13
  have hc13r : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-584731499/1000000000) := cos_encl2 _ (8337/2048) (isub (-3060593913/5000000000) (-584731499/1000000000) (imul_py (-1196937151/2000000000) (-5983817061/10000000000) pt244.1 hd13.1 (by norm_num)) (imul_nx (-136502071/10000000000) (136502071/10000000000) pt244.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3954165393/5000000000) := sin_encl2 _ (8337/2048) (iadd (-4056715979/5000000000) (-3954165393/5000000000) (imul_py (-1602292563/2000000000) (-8010299929/10000000000) pt244.2 hd13.1 (by norm_num)) (imul_nx (-101969143/10000000000) (101969143/10000000000) pt244.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-584731499/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3954165393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-832015857/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-779021051/5000000000) := imul_px (-832015857/5000000000) (-779021051/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2205618987/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2107208581/10000000000) := imul_px (-2205618987/10000000000) (-2107208581/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2496554459/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-719718343/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1838559707/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2987371611/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (934259282900089459/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2337874911873708653/64000000000000000) := imul_nn (934259282900089459/25600000000000000) (2337874911873708653/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2662635/524288) (2681109/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10437/2048) (9237/524288) (by norm_num) hx14
  have hc14r : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (244240857/625000000) := cos_encl2 _ (10437/2048) (isub (3580544299/10000000000) (244240857/625000000) (imul_nn (233994277/625000000) (3744489579/10000000000) pt245.1 hd14.1 (by norm_num)) (imul_nx (-163364133/10000000000) (163364133/10000000000) pt245.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9205065099/10000000000) := sin_encl2 _ (10437/2048) (iadd (-291826449/312500000) (-9205065099/10000000000) (imul_py (-9272475279/10000000000) (-2317759047/2500000000) pt245.2 hd14.1 (by norm_num)) (imul_px (-65971089/10000000000) (65971089/10000000000) pt245.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (244240857/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9205065099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (229570769/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (127888177/1250000000) := imul_nn (229570769/2500000000) (127888177/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-244487531/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-590193473/2500000000) := imul_px (-244487531/1000000000) (-590193473/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1578271383/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-41633127/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-606315603/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (626597719/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76694689745389095991/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74968561621944133/2000000000000000) := imul_nn (76694689745389095991/2048000000000000000) (74968561621944133/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3162623/524288) (3181569/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12391/2048) (9473/524288) (by norm_num) hx15
  have hc15r : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442932427/2500000000) := cos_encl2 _ (12391/2048) (isub (9686740743/10000000000) (2442932427/2500000000) (imul_nn (9728441099/10000000000) (1216253669/1250000000) pt246.1 hd15.1 (by norm_num)) (imul_nx (-10425089/2500000000) (10425089/2500000000) pt246.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131745437/10000000000) := sin_encl2 _ (12391/2048) (iadd (-248373261/1000000000) (-2131745437/10000000000) (imul_py (-576981847/2500000000) (-2307550659/10000000000) pt246.2 hd15.1 (by norm_num)) (imul_px (-87902611/5000000000) (87902611/5000000000) pt246.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2442932427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2131745437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2397482213/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1235116289/5000000000) := imul_nn (2397482213/10000000000) (1235116289/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-313936089/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-10552201/200000000) := imul_px (-313936089/5000000000) (-10552201/200000000) hp15 hs15 (by norm_num)
  have hS15 : (81921083/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (513475327/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1234187781/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (98987669/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39261242601263122141/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4912334068629917703/128000000000000000) := imul_nn (39261242601263122141/1024000000000000000) (4912334068629917703/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (336491/524288) (355733/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (169/256) (9621/524288) (by norm_num) hx16
  have hc16r : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8011497503/10000000000) := cos_encl2 _ (169/256) (isub (7785100977/10000000000) (8011497503/10000000000) (imul_nn (493602141/625000000) (30855329/39062500) pt247.1 hd16.1 (by norm_num)) (imul_px (-112533279/10000000000) (112533279/10000000000) pt247.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6277353551/10000000000) := sin_encl2 _ (169/256) (iadd (5986419537/10000000000) (6277353551/10000000000) (imul_nn (153284257/250000000) (766550351/1250000000) pt247.2 hd16.1 (by norm_num)) (imul_px (-144950743/10000000000) (144950743/10000000000) pt247.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8011497503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6277353551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (372751701/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (979979/5000000) := imul_nn (372751701/2000000000) (979979/5000000) hp16 hc16 (by norm_num)
  have hi16 : (179144117/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (767855779/5000000000) := imul_nn (179144117/1250000000) (767855779/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (536593867/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1003464827/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (39793031/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1634699227/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20059858779247367899/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20078982969332745657/512000000000000000) := imul_nn (20059858779247367899/512000000000000000) (20078982969332745657/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (776101/524288) (795739/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1535/1024) (9819/524288) (by norm_num) hx17
  have hc17r : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (903913231/10000000000) := cos_encl2 _ (1535/1024) (isub (106037337/2000000000) (903913231/10000000000) (imul_nn (179246769/2500000000) (17927821/250000000) pt248.1 hd17.1 (by norm_num)) (imul_px (-186800391/10000000000) (186800391/10000000000) pt248.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987684591/10000000000) := sin_encl2 _ (1535/1024) (iadd (9959074819/10000000000) (9987684591/10000000000) (imul_nn (9972505093/10000000000) (9974254317/10000000000) pt248.2 hd17.1 (by norm_num)) (imul_px (-6715137/5000000000) (6715137/5000000000) pt248.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (903913231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9987684591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (123020719/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (53608013/2500000000) := imul_nn (123020719/10000000000) (53608013/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (2310832369/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2369342131/10000000000) := imul_nn (2310832369/10000000000) (2369342131/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1402995027/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (26426821/62500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (627449381/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (2002020679/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp229 rp230 h1 h2
  have hx18r : (10232277319418829863/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1024203232410823211/25600000000000000) := imul_nn (10232277319418829863/256000000000000000) (1024203232410823211/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2380547/1048576) (2420989/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4689/2048) (20221/1048576) (by norm_num) hx18
  have hc18r : (-6729615877/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3219057423/5000000000) := cos_encl2 _ (4689/2048) (isub (-6729615877/10000000000) (-3219057423/5000000000) (imul_py (-263379101/400000000) (-3291626599/5000000000) pt249.1 hd18.1 (by norm_num)) (imul_px (-9071147/625000000) (9071147/625000000) pt249.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (29591553/40000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3826620547/5000000000) := sin_encl2 _ (4689/2048) (iadd (29591553/40000000) (3826620547/5000000000) (imul_nn (150497299/200000000) (3763132197/5000000000) pt249.2 hd18.1 (by norm_num)) (imul_nx (-1269767/100000000) (1269767/100000000) pt249.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6729615877/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3219057423/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (29591553/40000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3826620547/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-310154083/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-725234687/5000000000) := imul_px (-310154083/2000000000) (-725234687/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (13021099/78125000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1763610299/10000000000) := imul_nn (13021099/78125000) (1763610299/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1255219639/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1388910993/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1044124549/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5767651657/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp231 rp232 h1 h2
  have hx19r : (83389456328946097179/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2608404880669863779/64000000000000000) := imul_nn (83389456328946097179/2048000000000000000) (2608404880669863779/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1582287/524288) (1602865/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6221/2048) (10289/524288) (by norm_num) hx19
  have hc19r : (-9966345871/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396947469/400000000) := cos_encl2 _ (6221/2048) (isub (-9966345871/10000000000) (-396947469/400000000) (imul_py (-62162337/62500000) (-2486014669/2500000000) pt250.1 hd19.1 (by norm_num)) (imul_px (-20371951/10000000000) (20371951/10000000000) pt250.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (842689731/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1233263339/10000000000) := sin_encl2 _ (6221/2048) (iadd (842689731/10000000000) (1233263339/10000000000) (imul_nn (518938293/5000000000) (259519121/2500000000) pt250.2 hd19.1 (by norm_num)) (imul_nx (-39037371/2000000000) (39037371/2000000000) pt250.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9966345871/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-396947469/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (842689731/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (1233263339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2234442373/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1087139873/5000000000) := imul_px (-2234442373/10000000000) (-1087139873/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (92316659/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (27649611/1000000000) := imul_nn (92316659/5000000000) (27649611/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-489611367/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (3772139/62500000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2180565757/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (6044147767/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp260 rp261 h1 h2
  have hx20r : (84842133719295900729/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (21230754622683484169/512000000000000000) := imul_nn (84842133719295900729/2048000000000000000) (21230754622683484169/512000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (244299/65536) (246901/65536) hx20r (by norm_num)
  have hd20 := dtrig _ (7675/2048) (1301/65536) (by norm_num) hx20
  have hc20r : (-8332589759/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-506552319/625000000) := cos_encl2 _ (7675/2048) (isub (-8332589759/10000000000) (-506552319/625000000) (imul_py (-8219523239/10000000000) (-1027237953/1250000000) pt251.1 hd20.1 (by norm_num)) (imul_nx (-2826663/250000000) (2826663/250000000) pt251.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-585873437/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2765634661/5000000000) := sin_encl2 _ (7675/2048) (iadd (-585873437/1000000000) (-2765634661/5000000000) (imul_py (-5695562987/10000000000) (-1138888141/2000000000) pt251.2 hd20.1 (by norm_num)) (imul_nx (-163171383/10000000000) (163171383/10000000000) pt251.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-8332589759/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-506552319/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-585873437/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2765634661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-182012419/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1729419633/10000000000) := imul_px (-182012419/1000000000) (-1729419633/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1279749089/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-590134363/5000000000) := imul_px (-1279749089/10000000000) (-590134363/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-699836731/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1125877393/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (123255297/400000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (4863879041/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp262 rp263 h1 h2
  have hx21r : (86223919958738384401/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (134853315725951599/3200000000000000) := imul_nn (86223919958738384401/2048000000000000000) (134853315725951599/3200000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4616009/1048576) (4658359/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9057/2048) (21175/1048576) (by norm_num) hx21
  have hc21r : (-305327531/1000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-666419651/2500000000) := cos_encl2 _ (9057/2048) (isub (-305327531/1000000000) (-666419651/2500000000) (imul_py (-2859768511/10000000000) (-2859185403/10000000000) pt254.1 hd21.1 (by norm_num)) (imul_nx (-193506799/10000000000) (193506799/10000000000) pt254.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-75313403/78125000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9522661101/10000000000) := sin_encl2 _ (9057/2048) (iadd (-75313403/78125000) (-9522661101/10000000000) (imul_py (-1916473053/2000000000) (-479020571/500000000) pt254.2 hd21.1 (by norm_num)) (imul_nx (-57750319/10000000000) (57750319/10000000000) pt254.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-305327531/1000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-666419651/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-75313403/78125000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9522661101/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-325309493/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-554674387/10000000000) := imul_px (-325309493/5000000000) (-554674387/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2054201337/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-990737631/5000000000) := imul_px (-2054201337/10000000000) (-990737631/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-344996591/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-84027589/500000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (32099409/312500000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (2882403779/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (203504317/2500000000) (1698030097/10000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (2840898007/2000000000) (39897647621/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (-6831499353/5000000000) (-11648162127/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (1355508597/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (29947515591/10000000000) := iadd (1355508597/10000000000) (29947515591/10000000000) (iadd (15018507303/10000000000) (20797838859/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5969215919/1250000000) (-2904962583/1250000000) hT hS21 (by norm_num)
  have f2 := imul_py (-141868311/1000000000) (-497540839/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-43138228077/10000000000) (-20805490251/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (-5645206011/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (21317210523/10000000000) := isub (-5645206011/10000000000) (21317210523/10000000000) (isub (-47256186513/10000000000) (-10910508777/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (134335203/5000000000) (320226533/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-1777114853/625000000) (-6850263781/2500000000) hT hi21 (by norm_num)
  have hY := iadd (-14082583621/5000000000) (-27080828591/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1125716981/1250000000) (-3835188797/5000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (23994427/250000000) (1011052221/10000000000) hM hi21 (by norm_num)
  have hYI := isub (-10016788069/10000000000) (-4315077337/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-383698249817/2000000000) (-1914765169619/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (86428833/400000000) (1081390381/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (10620711967/1000000000) (124820683113/10000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-888557427/10000000000) (-214070743/5000000000) hwi hi21 (by norm_num)
  have hZ := iadd (105318562243/10000000000) (124392541627/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-140714623/5000000000) (-119849649/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (379405981613/10000000000) (39409672889/1000000000) hw hi21 (by norm_num)
  have hZI := isub (-49297269767/1250000000) (-189762915631/5000000000) g3 g4 (by norm_num)
  have hPR2 : (7656926847/5000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (44523720409/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1447560683/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (24819549673/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7656926847/5000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 21 σ t (65/128) (33/64) (7087/512) (1787519/8388608) (7656926847/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (28321/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (28321/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp111 rp112 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9815310650331689857/1024000000000000000) := imul_nn (4902976581684185529/512000000000000000) (9815310650331689857/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452589/1048576) (3462483/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (4947/1048576) (by norm_num) hx2
  have hc2r : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9871493431/10000000000) := cos_encl2 _ (6753/2048) (isub (-154472531/156250000) (-9871493431/10000000000) (imul_py (-9878922679/10000000000) (-154356449/156250000) pt175.1 hd2.1 (by norm_num)) (imul_nx (-1463861/2000000000) (1463861/2000000000) pt175.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150479011/1000000000) := sin_encl2 _ (6753/2048) (iadd (-1598021471/10000000000) (-150479011/1000000000) (imul_py (-193926803/1250000000) (-1551397157/10000000000) pt175.2 hd2.1 (by norm_num)) (imul_nx (-46607047/10000000000) (46607047/10000000000) pt175.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9871493431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-150479011/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-864415939/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6867716733/10000000000) := imul_px (-864415939/1250000000) (-6867716733/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-139725007/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-523450291/5000000000) := imul_px (-139725007/1250000000) (-523450291/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (385584061/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3132283267/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-139725007/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-523450291/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp113 rp114 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31113798627394720679/2048000000000000000) := imul_nn (7771034023887283583/512000000000000000) (31113798627394720679/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1369119/524288) (1376737/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (3809/524288) (by norm_num) hx3
  have hc3r : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078378979/1250000000) := cos_encl2 _ (5363/2048) (isub (-8699828507/10000000000) (-1078378979/1250000000) (imul_py (-8663544489/10000000000) (-173266317/200000000) pt178.1 hd3.1 (by norm_num)) (imul_px (-18142009/5000000000) (18142009/5000000000) pt178.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (40457903/80000000) := sin_encl2 _ (5363/2048) (iadd (616402899/1250000000) (40457903/80000000) (imul_nn (4994164631/10000000000) (1248574109/2500000000) pt178.2 hd3.1 (by norm_num)) (imul_nx (-62941439/10000000000) (62941439/10000000000) pt178.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078378979/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (40457903/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-987472841/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4854205359/10000000000) := imul_px (-987472841/2000000000) (-4854205359/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2774670421/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (179381591/625000000) := imul_nn (2774670421/10000000000) (179381591/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-1852691717/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-430480523/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (331374073/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (911602437/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp115 rp116 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963062130065080519/102400000000000000) := imul_nn (9805953163374949413/512000000000000000) (1963062130065080519/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317397/1048576) (336939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (9771/1048576) (by norm_num) hx4
  have hc4r : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4772892207/5000000000) := cos_encl2 _ (639/2048) (isub (948816141/1000000000) (4772892207/5000000000) (imul_nn (9516766313/10000000000) (9517179511/10000000000) pt181.1 hd4.1 (by norm_num)) (imul_px (-28604903/10000000000) (28604903/10000000000) pt181.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3158422879/10000000000) := sin_encl2 _ (639/2048) (iadd (745230187/2500000000) (3158422879/10000000000) (imul_nn (122784207/400000000) (767434613/2500000000) pt181.2 hd4.1 (by norm_num)) (imul_px (-88684427/10000000000) (88684427/10000000000) pt181.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4772892207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3158422879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2296207579/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4670620433/10000000000) := imul_nn (2296207579/5000000000) (4670620433/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (180351401/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1545372679/10000000000) := imul_nn (180351401/1250000000) (1545372679/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2739723441/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2948698341/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3099681573/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3368577553/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp117 rp118 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558089111807135179/204800000000000000) := imul_nn (22768718147192013549/1024000000000000000) (4558089111807135179/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3549691/1048576) (3572229/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (11269/1048576) (by norm_num) hx5
  have hc5r : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-965053047/1000000000) := cos_encl2 _ (6955/2048) (isub (-970518269/1000000000) (-965053047/1000000000) (imul_py (-967813603/1000000000) (-967757713/1000000000) pt184.1 hd5.1 (by norm_num)) (imul_nx (-1352333/500000000) (1352333/500000000) pt184.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2412525111/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2620691449/10000000000) (-2412525111/10000000000) (imul_py (-629170237/2500000000) (-629133903/2500000000) pt184.2 hd5.1 (by norm_num)) (imul_nx (-104010501/10000000000) (104010501/10000000000) pt184.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-965053047/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2412525111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2116252427/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2078040143/5000000000) := imul_px (-2116252427/5000000000) (-2078040143/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-285725927/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1038973773/10000000000) := imul_px (-285725927/2500000000) (-1038973773/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1492781413/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-241476389/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (391355573/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (116480189/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp119 rp120 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10148883985606590269/409600000000000000) := imul_nn (25348021211156080787/1024000000000000000) (10148883985606590269/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1547707/262144) (1553989/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (3141/262144) (by norm_num) hx6
  have hc6r : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9376483247/10000000000) := cos_encl2 _ (3029/512) (isub (2322447173/2500000000) (9376483247/10000000000) (imul_nn (9332800973/10000000000) (4666735483/5000000000) pt187.1 hd6.1 (by norm_num)) (imul_nx (-43012281/10000000000) (43012281/10000000000) pt187.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1738830521/5000000000) := sin_encl2 _ (3029/512) (iadd (-3701585359/10000000000) (-1738830521/5000000000) (imul_py (-897438011/2500000000) (-3589494357/10000000000) pt187.2 hd6.1 (by norm_num)) (imul_px (-22366663/2000000000) (22366663/2000000000) pt187.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9376483247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1738830521/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3636571281/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (372225329/1000000000) := imul_nn (3636571281/10000000000) (372225329/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-293889253/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-170170209/1250000000) := imul_px (-293889253/2000000000) (-170170209/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (535947467/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (502974269/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (1218329/25000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (242060527/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp121 rp122 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13777530332855188371/512000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (13777530332855188371/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835889/1048576) (1862799/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (13455/1048576) (by norm_num) hx7
  have hc7r : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1790723789/10000000000) := cos_encl2 _ (903/512) (isub (-2042756621/10000000000) (-1790723789/10000000000) (imul_py (-479204777/2500000000) (-958330651/5000000000) pt190.1 hd7.1 (by norm_num)) (imul_px (-125937513/10000000000) (125937513/10000000000) pt190.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (614947941/625000000) := sin_encl2 _ (903/512) (iadd (9789167009/10000000000) (614947941/625000000) (imul_nn (4906881517/5000000000) (9814571031/10000000000) pt190.2 hd7.1 (by norm_num)) (imul_nx (-983841/400000000) (983841/400000000) pt190.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1790723789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (614947941/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-748967797/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-646654621/10000000000) := imul_px (-748967797/10000000000) (-646654621/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3535000833/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (721497529/2000000000) := imul_nn (3535000833/10000000000) (721497529/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1394822071/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (467054181/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4022332433/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4575729753/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp123 rp124 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58891863901939869367/2048000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (58891863901939869367/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770295/1048576) (3799113/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (14409/1048576) (by norm_num) hx8
  have hc8r : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8862900193/10000000000) := cos_encl2 _ (231/64) (isub (-8987665891/10000000000) (-8862900193/10000000000) (imul_py (-22314261/25000000) (-2231215421/2500000000) pt193.1 hd8.1 (by norm_num)) (imul_nx (-61961491/10000000000) (61961491/10000000000) pt193.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548250201/1250000000) := sin_encl2 _ (231/64) (iadd (-926346469/2000000000) (-548250201/1250000000) (imul_py (-2254539919/5000000000) (-901730823/2000000000) pt193.2 hd8.1 (by norm_num)) (imul_nx (-122652507/10000000000) (122652507/10000000000) pt193.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8862900193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-548250201/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1538017761/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2984451427/10000000000) := imul_px (-1538017761/5000000000) (-2984451427/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-99075871/625000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1476921603/10000000000) := imul_px (-99075871/625000000) (-1476921603/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1681213451/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1116234703/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2437118497/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (61976163/200000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp125 rp126 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62227597254764320631/2048000000000000000) := imul_nn (7771034023890565687/256000000000000000) (62227597254764320631/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476477/1048576) (5506947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (15235/1048576) (by norm_num) hx9
  have hc9r : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1284282913/2500000000) := cos_encl2 _ (5363/1024) (isub (4885140643/10000000000) (1284282913/2500000000) (imul_nn (626358959/1250000000) (5011400623/10000000000) pt196.1 hd9.1 (by norm_num)) (imul_nx (-125731029/10000000000) (125731029/10000000000) pt196.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85799367/100000000) := sin_encl2 _ (5363/1024) (iadd (-8726473657/10000000000) (-85799367/100000000) (imul_py (-8653661873/10000000000) (-2163187121/2500000000) pt196.2 hd9.1 (by norm_num)) (imul_px (-9101473/1250000000) (9101473/1250000000) pt196.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1284282913/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-85799367/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (773322337/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (827293521/5000000000) := imul_nn (773322337/5000000000) (827293521/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1405328033/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-339553003/1250000000) := imul_px (-1405328033/5000000000) (-339553003/1250000000) hp9 hs9 (by norm_num)
  have hS9 : (-134568777/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (538352339/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-373537569/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (191192063/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp127 rp128 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32605756209354819549/1024000000000000000) := imul_nn (3257467131057352717/102400000000000000) (32605756209354819549/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (446711/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (16119/1048576) (by norm_num) hx10
  have hc10r : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1846000669/2000000000) := cos_encl2 _ (841/2048) (isub (9106187671/10000000000) (1846000669/2000000000) (imul_nn (4583776927/5000000000) (4584318581/5000000000) pt199.1 hd10.1 (by norm_num)) (imul_px (-61366183/10000000000) (61366183/10000000000) pt199.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2066473203/5000000000) := sin_encl2 _ (841/2048) (iadd (120330909/312500000) (2066473203/5000000000) (imul_nn (498941489/1250000000) (1996001791/5000000000) pt199.2 hd10.1 (by norm_num)) (imul_px (-17617853/1250000000) (17617853/1250000000) pt199.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1846000669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2066473203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2728342509/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2815639621/10000000000) := imul_nn (2728342509/10000000000) (2815639621/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (230738181/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (315191859/2500000000) := imul_nn (230738181/2000000000) (315191859/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (648443433/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (83849799/250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (97519167/1250000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (821575781/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp129 rp130 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67910792020947927423/2048000000000000000) := imul_nn (16961512212132649399/512000000000000000) (67910792020947927423/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (914375/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (8391/524288) (by norm_num) hx11
  have hc11r : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-140756789/1000000000) := cos_encl2 _ (3539/2048) (isub (-1723911243/10000000000) (-140756789/1000000000) (imul_py (-782919919/5000000000) (-313127859/2000000000) pt202.1 hd11.1 (by norm_num)) (imul_px (-31614281/2000000000) (31614281/2000000000) pt202.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950853529/5000000000) := sin_encl2 _ (3539/2048) (iadd (9850320961/10000000000) (4950853529/5000000000) (imul_nn (9875381543/10000000000) (2469161619/2500000000) pt202.2 hd11.1 (by norm_num)) (imul_nx (-12530291/5000000000) (12530291/5000000000) pt202.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-140756789/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4950853529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-50066477/1000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-100300967/2500000000) := imul_px (-50066477/1000000000) (-100300967/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (1403835261/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (359461363/1250000000) := imul_nn (1403835261/5000000000) (359461363/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (1046554481/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (738197023/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1793911929/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2259421233/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp131 rp132 h1 h2
  have hx12r : (35153974374537580261/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70375041228671238653/2048000000000000000) := imul_nn (35153974374537580261/1024000000000000000) (70375041228671238653/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3055679/1048576) (3090369/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (17345/1048576) (by norm_num) hx12
  have hc12r : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9742398839/10000000000) := cos_encl2 _ (3001/1024) (isub (-61331261/62500000) (-9742398839/10000000000) (imul_py (-9778369191/10000000000) (-611064463/625000000) pt205.1 hd12.1 (by norm_num)) (imul_px (-34632569/10000000000) (34632569/10000000000) pt205.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (563857179/2500000000) := sin_encl2 _ (3001/1024) (iadd (96582243/500000000) (563857179/2500000000) (imul_nn (2093393569/10000000000) (2093680007/10000000000) pt205.2 hd12.1 (by norm_num)) (imul_nx (-161748709/10000000000) (161748709/10000000000) pt205.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9742398839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (563857179/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1362445839/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-331658951/1250000000) := imul_px (-1362445839/5000000000) (-331658951/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (32879341/625000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (313145717/5000000000) := imul_nn (32879341/625000000) (313145717/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-157945679/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (74879121/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2056946657/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (51451339/100000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp133 rp134 h1 h2
  have hx13r : (36286338559995094053/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264193075269348003/204800000000000000) := imul_nn (36286338559995094053/1024000000000000000) (7264193075269348003/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4214719/1048576) (4250689/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (17985/1048576) (by norm_num) hx13
  have hc13r : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6120223001/10000000000) := cos_encl2 _ (8267/2048) (isub (-1597197369/2500000000) (-6120223001/10000000000) (imul_py (-6254966269/10000000000) (-6107467/9765625) pt208.1 hd13.1 (by norm_num)) (imul_nx (-133823207/10000000000) (133823207/10000000000) pt208.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1538767383/2000000000) := sin_encl2 _ (8267/2048) (iadd (-7909552843/10000000000) (-1538767383/2000000000) (imul_py (-1950567177/2500000000) (-156022421/200000000) pt208.2 hd13.1 (by norm_num)) (imul_nx (-21456827/2000000000) (21456827/2000000000) pt208.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6120223001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1538767383/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1702322201/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-12487553/78125000) := imul_px (-1702322201/10000000000) (-12487553/78125000) hp13 hc13 (by norm_num)
  have hi13 : (-2107536561/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2009384481/10000000000) := imul_px (-2107536561/10000000000) (-2009384481/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2334104917/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-12988903/100000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2006356753/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3135749419/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp135 rp136 h1 h2
  have hx14r : (466684300525672313/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9342592829007380099/256000000000000000) := imul_nn (466684300525672313/12800000000000000) (9342592829007380099/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5288479/1048576) (5325281/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (18401/1048576) (by norm_num) hx14
  have hc14r : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (358118519/1000000000) := cos_encl2 _ (10365/2048) (isub (3250803751/10000000000) (358118519/1000000000) (imul_nn (3415731459/10000000000) (1708128741/5000000000) pt211.1 hd14.1 (by norm_num)) (imul_nx (-41231927/2500000000) (41231927/2500000000) pt211.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373478529/400000000) := sin_encl2 _ (10365/2048) (iadd (-2364577789/2500000000) (-373478529/400000000) (imul_py (-587397547/625000000) (-9396913629/10000000000) pt211.2 hd14.1 (by norm_num)) (imul_px (-14987601/2500000000) (14987601/2500000000) pt211.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (358118519/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-373478529/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (408351459/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (918448511/10000000000) := imul_nn (408351459/5000000000) (918448511/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-37901959/156250000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1172867651/5000000000) := imul_px (-37901959/156250000) (-1172867651/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1517401999/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-380441789/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-419368623/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (790014117/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp137 rp138 h1 h2
  have hx15r : (38310786194979680837/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299588631818128939/8000000000000000) := imul_nn (38310786194979680837/1024000000000000000) (299588631818128939/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3143965/524288) (3162851/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (9443/524288) (by norm_num) hx15
  have hc15r : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9689388493/10000000000) := cos_encl2 _ (6159/1024) (isub (959225019/1000000000) (9689388493/10000000000) (imul_nn (301251169/312500000) (385664051/400000000) pt214.1 hd15.1 (by norm_num)) (imul_nx (-23893609/5000000000) (23893609/5000000000) pt214.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239562081/5000000000) := sin_encl2 _ (6159/1024) (iadd (-353358259/1250000000) (-1239562081/5000000000) (imul_py (-2653210293/10000000000) (-2652779941/10000000000) pt214.2 hd15.1 (by norm_num)) (imul_px (-173655779/10000000000) (173655779/10000000000) pt214.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9689388493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1239562081/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (116219761/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (299767553/1250000000) := imul_nn (116219761/500000000) (299767553/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-349827123/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-120148333/2000000000) := imul_px (-349827123/5000000000) (-120148333/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (806993221/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (403539727/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1119022869/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (47318113/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp139 rp140 h1 h2
  have hx16r : (19611906326756448887/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19630621300644546249/512000000000000000) := imul_nn (19611906326756448887/512000000000000000) (19630621300644546249/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (634511/1048576) (673137/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (19313/1048576) (by norm_num) hx16
  have hc16r : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4112869691/5000000000) := cos_encl2 _ (1277/2048) (isub (4004635069/5000000000) (4112869691/5000000000) (imul_nn (8116816267/10000000000) (8118193253/10000000000) pt217.1 hd16.1 (by norm_num)) (imul_px (-107546129/10000000000) (107546129/10000000000) pt217.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5988610531/10000000000) := sin_encl2 _ (1277/2048) (iadd (2844286643/5000000000) (5988610531/10000000000) (imul_nn (5838096703/10000000000) (2919543557/5000000000) pt217.2 hd16.1 (by norm_num)) (imul_px (-149523417/10000000000) (149523417/10000000000) pt217.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4112869691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5988610531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1876338211/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1969250093/10000000000) := imul_nn (1876338211/10000000000) (1969250093/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1332666677/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (89604953/625000000) := imul_nn (1332666677/10000000000) (89604953/625000000) hp16 hs16 (by norm_num)
  have hS16 : (335416429/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (498368591/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (6676369/312500000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (16229517/100000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp141 rp142 h1 h2
  have hx17r : (10020367294587497393/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80239435117041440631/2048000000000000000) := imul_nn (10020367294587497393/256000000000000000) (80239435117041440631/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (189077/131072) (194027/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (2993/2048) (2475/131072) (by norm_num) hx17
  have hc17r : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (639612781/5000000000) := cos_encl2 _ (2993/2048) (isub (451816211/5000000000) (639612781/5000000000) (imul_nn (1091331693/10000000000) (1091526291/10000000000) pt220.1 hd17.1 (by norm_num)) (imul_px (-187699271/10000000000) (187699271/10000000000) pt220.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992172207/2000000000) := sin_encl2 _ (2993/2048) (iadd (4958933427/5000000000) (1992172207/2000000000) (imul_nn (4969238937/5000000000) (1988050003/2000000000) pt220.2 hd17.1 (by norm_num)) (imul_px (-1030551/500000000) (1030551/500000000) pt220.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (639612781/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1992172207/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (41016477/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (74205679/2500000000) := imul_nn (41016477/2000000000) (74205679/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (450178577/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2311249799/10000000000) := imul_nn (450178577/2000000000) (2311249799/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2888413817/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1070942861/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2464536693/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3934201499/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp264 rp265 h1 h2
  have hx18r : (5111261157367966741/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4092910927770131813/102400000000000000) := imul_nn (5111261157367966741/128000000000000000) (4092910927770131813/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2340631/1048576) (2381033/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4611/2048) (20201/1048576) (by norm_num) hx18
  have hc18r : (-6442846769/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3071119737/5000000000) := cos_encl2 _ (4611/2048) (isub (-6442846769/10000000000) (-3071119737/5000000000) (imul_py (-6293127041/10000000000) (-3145979601/5000000000) pt223.1 hd18.1 (by norm_num)) (imul_px (-9357483/625000000) (9357483/625000000) pt223.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (191221037/250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (986595007/1250000000) := sin_encl2 _ (4611/2048) (iadd (191221037/250000000) (986595007/1250000000) (imul_nn (7770079673/10000000000) (7771521863/10000000000) pt223.2 hd18.1 (by norm_num)) (imul_nx (-121238193/10000000000) (121238193/10000000000) pt223.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6442846769/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3071119737/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (191221037/250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (986595007/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-145153737/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-10569629/78125000) := imul_px (-145153737/1000000000) (-10569629/78125000) hp18 hc18 (by norm_num)
  have hi18 : (842381137/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (177819473/1000000000) := imul_nn (842381137/5000000000) (177819473/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (1436876447/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (732714733/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4149298967/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5712396229/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp266 rp267 h1 h2
  have hx19r : (41654978238254314353/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10423682041124765357/256000000000000000) := imul_nn (41654978238254314353/1024000000000000000) (10423682041124765357/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3124309/1048576) (3165099/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (3071/1024) (20395/1048576) (by norm_num) hx19
  have hc19r : (-9926178257/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4934516813/5000000000) := cos_encl2 _ (3071/1024) (isub (-9926178257/10000000000) (-4934516813/5000000000) (imul_py (-9898542121/10000000000) (-4948334881/5000000000) pt226.1 hd19.1 (by norm_num)) (imul_px (-3454517/1250000000) (3454517/1250000000) pt226.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (1228070033/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (322679161/2000000000) := sin_encl2 _ (3071/1024) (iadd (1228070033/10000000000) (322679161/2000000000) (imul_nn (177574817/1250000000) (710433651/5000000000) pt226.2 hd19.1 (by norm_num)) (imul_nx (-192528503/10000000000) (192528503/10000000000) pt226.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9926178257/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4934516813/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (1228070033/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (322679161/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-10874143/50000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-422626497/2000000000) := imul_px (-10874143/50000000) (-422626497/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (52590249/2000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (706991/20000000) := imul_nn (52590249/2000000000) (706991/20000000) hp19 hs19 (by norm_num)
  have hS19 : (-737952153/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (817726447/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1103062553/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (6065891729/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-49510781/1250000000) (14297823/400000000) hM hS19 (by norm_num)
  have e2 := imul_nn (60957132567/10000000000) (83882870927/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-206608717/50000000) (-8029903443/2000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (19239302919/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (44090799287/10000000000) := iadd (19239302919/10000000000) (44090799287/10000000000) (iadd (60561046319/10000000000) (42120158251/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-318901717/312500000) (5654011403/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-2938166307/10000000000) (-2102712991/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (999214731/2000000000) (13432829/20000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-14818556453/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (4625057729/5000000000) := isub (-14818556453/10000000000) (4625057729/5000000000) (isub (-8102141953/10000000000) (14246189113/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1007039699/10000000000) (263358151/2500000000) hM hr19 (by norm_num)
  have u2 := imul_nn (908196109/2500000000) (4888352567/10000000000) hT hi19 (by norm_num)
  have hY := iadd (927964827/2000000000) (5941785171/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-30074863663/10000000000) (-14596916633/5000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-171224383/10000000000) (-62656351/5000000000) hM hi19 (by norm_num)
  have hYI := isub (-29949550961/10000000000) (-29022608883/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-382968170643/2000000000) (-477779562473/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (4317321777/10000000000) (1620540619/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (100961151413/2500000000) (416445065203/10000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (113524513/10000000000) (229141527/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (80791626033/2000000000) (41667420673/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-281951847/2000000000) (-912307289/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-67688762483/10000000000) (-10050618463/2000000000) hw hi19 (by norm_num)
  have hZI := isub (1221083327/250000000) (33388227597/5000000000) g3 g4 (by norm_num)
  have hPR2 : (18040156517/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (43598405671/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-93026867/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (24517770129/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18040156517/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 19 σ t (33/64) (67/128) (28321/2048) (3675893/16777216) (18040156517/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (28321/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (28321/2048) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp143 rp144 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9815310650331689857/1024000000000000000) := imul_nn (4902976581684185529/512000000000000000) (9815310650331689857/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452589/1048576) (3462483/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (4947/1048576) (by norm_num) hx2
  have hc2r : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9871493431/10000000000) := cos_encl2 _ (6753/2048) (isub (-154472531/156250000) (-9871493431/10000000000) (imul_py (-9878922679/10000000000) (-154356449/156250000) pt175.1 hd2.1 (by norm_num)) (imul_nx (-1463861/2000000000) (1463861/2000000000) pt175.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150479011/1000000000) := sin_encl2 _ (6753/2048) (iadd (-1598021471/10000000000) (-150479011/1000000000) (imul_py (-193926803/1250000000) (-1551397157/10000000000) pt175.2 hd2.1 (by norm_num)) (imul_nx (-46607047/10000000000) (46607047/10000000000) pt175.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9871493431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-150479011/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3438990213/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6830627179/10000000000) := imul_px (-3438990213/5000000000) (-6830627179/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-555881619/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-520623363/5000000000) := imul_px (-555881619/5000000000) (-520623363/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1561009787/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3169372821/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-555881619/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-520623363/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp145 rp146 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31113798627394720679/2048000000000000000) := imul_nn (7771034023887283583/512000000000000000) (31113798627394720679/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1369119/524288) (1376737/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (3809/524288) (by norm_num) hx3
  have hc3r : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078378979/1250000000) := cos_encl2 _ (5363/2048) (isub (-8699828507/10000000000) (-1078378979/1250000000) (imul_py (-8663544489/10000000000) (-173266317/200000000) pt178.1 hd3.1 (by norm_num)) (imul_px (-18142009/5000000000) (18142009/5000000000) pt178.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (40457903/80000000) := sin_encl2 _ (5363/2048) (iadd (616402899/1250000000) (40457903/80000000) (imul_nn (4994164631/10000000000) (1248574109/2500000000) pt178.2 hd3.1 (by norm_num)) (imul_nx (-62941439/10000000000) (62941439/10000000000) pt178.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078378979/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (40457903/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4895168739/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-962544069/2000000000) := imul_px (-4895168739/10000000000) (-962544069/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (275095753/1000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1422788549/5000000000) := imul_nn (275095753/1000000000) (1422788549/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-354629833/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-410836881/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (409798573/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (451082593/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp147 rp148 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963062130065080519/102400000000000000) := imul_nn (9805953163374949413/512000000000000000) (1963062130065080519/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317397/1048576) (336939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (9771/1048576) (by norm_num) hx4
  have hc4r : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4772892207/5000000000) := cos_encl2 _ (639/2048) (isub (948816141/1000000000) (4772892207/5000000000) (imul_nn (9516766313/10000000000) (9517179511/10000000000) pt181.1 hd4.1 (by norm_num)) (imul_px (-28604903/10000000000) (28604903/10000000000) pt181.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3158422879/10000000000) := sin_encl2 _ (639/2048) (iadd (745230187/2500000000) (3158422879/10000000000) (imul_nn (122784207/400000000) (767434613/2500000000) pt181.2 hd4.1 (by norm_num)) (imul_px (-88684427/10000000000) (88684427/10000000000) pt181.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4772892207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3158422879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4542945809/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2310154209/5000000000) := imul_nn (4542945809/10000000000) (2310154209/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (356817323/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (305745179/2000000000) := imul_nn (356817323/2500000000) (305745179/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (692449161/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1488480447/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (95826987/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3333056267/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp149 rp150 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558089111807135179/204800000000000000) := imul_nn (22768718147192013549/1024000000000000000) (4558089111807135179/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3549691/1048576) (3572229/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (11269/1048576) (by norm_num) hx5
  have hc5r : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-965053047/1000000000) := cos_encl2 _ (6955/2048) (isub (-970518269/1000000000) (-965053047/1000000000) (imul_py (-967813603/1000000000) (-967757713/1000000000) pt184.1 hd5.1 (by norm_num)) (imul_nx (-1352333/500000000) (1352333/500000000) pt184.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2412525111/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2620691449/10000000000) (-2412525111/10000000000) (imul_py (-629170237/2500000000) (-629133903/2500000000) pt184.2 hd5.1 (by norm_num)) (imul_nx (-104010501/10000000000) (104010501/10000000000) pt184.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-965053047/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2412525111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4179619607/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2052074873/5000000000) := imul_px (-4179619607/10000000000) (-2052074873/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1128623099/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-256497929/2500000000) := imul_px (-1128623099/10000000000) (-256497929/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1409822963/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-281797213/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (387568097/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2307064551/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp151 rp152 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10148883985606590269/409600000000000000) := imul_nn (25348021211156080787/1024000000000000000) (10148883985606590269/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1547707/262144) (1553989/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (3141/262144) (by norm_num) hx6
  have hc6r : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9376483247/10000000000) := cos_encl2 _ (3029/512) (isub (2322447173/2500000000) (9376483247/10000000000) (imul_nn (9332800973/10000000000) (4666735483/5000000000) pt187.1 hd6.1 (by norm_num)) (imul_nx (-43012281/10000000000) (43012281/10000000000) pt187.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1738830521/5000000000) := sin_encl2 _ (3029/512) (iadd (-3701585359/10000000000) (-1738830521/5000000000) (imul_py (-897438011/2500000000) (-3589494357/10000000000) pt187.2 hd6.1 (by norm_num)) (imul_px (-22366663/2000000000) (22366663/2000000000) pt187.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9376483247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1738830521/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1793010509/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (45881393/125000000) := imul_nn (1793010509/5000000000) (45881393/125000000) hp6 hc6 (by norm_num)
  have hi6 : (-1449019963/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-53697521/400000000) := imul_px (-1449019963/10000000000) (-53697521/400000000) hp6 hs6 (by norm_num)
  have hS6 : (435239611/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (635830647/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (244410261/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (482313263/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp153 rp154 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13777530332855188371/512000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (13777530332855188371/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835889/1048576) (1862799/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (13455/1048576) (by norm_num) hx7
  have hc7r : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1790723789/10000000000) := cos_encl2 _ (903/512) (isub (-2042756621/10000000000) (-1790723789/10000000000) (imul_py (-479204777/2500000000) (-958330651/5000000000) pt190.1 hd7.1 (by norm_num)) (imul_px (-125937513/10000000000) (125937513/10000000000) pt190.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (614947941/625000000) := sin_encl2 _ (903/512) (iadd (9789167009/10000000000) (614947941/625000000) (imul_nn (4906881517/5000000000) (9814571031/10000000000) pt190.2 hd7.1 (by norm_num)) (imul_nx (-983841/400000000) (983841/400000000) pt190.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1790723789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (614947941/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-737667701/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-636898253/10000000000) := imul_px (-737667701/10000000000) (-636898253/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3481666693/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3553059461/10000000000) := imul_nn (3481666693/10000000000) (3553059461/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (719265177/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (381284867/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (794097443/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4517685987/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp155 rp156 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58891863901939869367/2048000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (58891863901939869367/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770295/1048576) (3799113/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (14409/1048576) (by norm_num) hx8
  have hc8r : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8862900193/10000000000) := cos_encl2 _ (231/64) (isub (-8987665891/10000000000) (-8862900193/10000000000) (imul_py (-22314261/25000000) (-2231215421/2500000000) pt193.1 hd8.1 (by norm_num)) (imul_nx (-61961491/10000000000) (61961491/10000000000) pt193.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548250201/1250000000) := sin_encl2 _ (231/64) (iadd (-926346469/2000000000) (-548250201/1250000000) (imul_py (-2254539919/5000000000) (-901730823/2000000000) pt193.2 hd8.1 (by norm_num)) (imul_nx (-122652507/10000000000) (122652507/10000000000) pt193.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8862900193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-548250201/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3026467123/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2936358781/10000000000) := imul_px (-3026467123/10000000000) (-2936358781/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1559669199/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-181640237/1250000000) := imul_px (-1559669199/10000000000) (-181640237/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-1587936769/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-514967223/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (75338063/312500000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3064564091/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp157 rp158 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62227597254764320631/2048000000000000000) := imul_nn (7771034023890565687/256000000000000000) (62227597254764320631/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476477/1048576) (5506947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (15235/1048576) (by norm_num) hx9
  have hc9r : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1284282913/2500000000) := cos_encl2 _ (5363/1024) (isub (4885140643/10000000000) (1284282913/2500000000) (imul_nn (626358959/1250000000) (5011400623/10000000000) pt196.1 hd9.1 (by norm_num)) (imul_nx (-125731029/10000000000) (125731029/10000000000) pt196.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85799367/100000000) := sin_encl2 _ (5363/1024) (iadd (-8726473657/10000000000) (-85799367/100000000) (imul_py (-8653661873/10000000000) (-2163187121/2500000000) pt196.2 hd9.1 (by norm_num)) (imul_px (-9101473/1250000000) (9101473/1250000000) pt196.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1284282913/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-85799367/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (304064337/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1626427031/10000000000) := imul_nn (304064337/2000000000) (1626427031/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2762820501/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2670192073/10000000000) := imul_px (-2762820501/10000000000) (-2670192073/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-16903771/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (119298517/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-70400497/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (197186009/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp159 rp160 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32605756209354819549/1024000000000000000) := imul_nn (3257467131057352717/102400000000000000) (32605756209354819549/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (446711/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (16119/1048576) (by norm_num) hx10
  have hc10r : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1846000669/2000000000) := cos_encl2 _ (841/2048) (isub (9106187671/10000000000) (1846000669/2000000000) (imul_nn (4583776927/5000000000) (4584318581/5000000000) pt199.1 hd10.1 (by norm_num)) (imul_px (-61366183/10000000000) (61366183/10000000000) pt199.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2066473203/5000000000) := sin_encl2 _ (841/2048) (iadd (120330909/312500000) (2066473203/5000000000) (imul_nn (498941489/1250000000) (1996001791/5000000000) pt199.2 hd10.1 (by norm_num)) (imul_px (-17617853/1250000000) (17617853/1250000000) pt199.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1846000669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2066473203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2679700993/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2765442187/10000000000) := imul_nn (2679700993/10000000000) (2765442187/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1133122639/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (61914519/500000000) := imul_nn (1133122639/10000000000) (61914519/500000000) hp10 hs10 (by norm_num)
  have hS10 : (2612085909/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (840483693/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (390560077/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (816331199/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp161 rp162 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67910792020947927423/2048000000000000000) := imul_nn (16961512212132649399/512000000000000000) (67910792020947927423/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (914375/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (8391/524288) (by norm_num) hx11
  have hc11r : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-140756789/1000000000) := cos_encl2 _ (3539/2048) (isub (-1723911243/10000000000) (-140756789/1000000000) (imul_py (-782919919/5000000000) (-313127859/2000000000) pt202.1 hd11.1 (by norm_num)) (imul_px (-31614281/2000000000) (31614281/2000000000) pt202.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950853529/5000000000) := sin_encl2 _ (3539/2048) (iadd (9850320961/10000000000) (4950853529/5000000000) (imul_nn (9875381543/10000000000) (2469161619/2500000000) pt202.2 hd11.1 (by norm_num)) (imul_nx (-12530291/5000000000) (12530291/5000000000) pt202.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-140756789/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4950853529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-98274561/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-393757873/10000000000) := imul_px (-98274561/2000000000) (-393757873/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2755562601/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (705580057/2500000000) := imul_nn (2755562601/10000000000) (705580057/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (132544569/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2968176899/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (707336551/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2227491313/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp163 rp164 h1 h2
  have hx12r : (35153974374537580261/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70375041228671238653/2048000000000000000) := imul_nn (35153974374537580261/1024000000000000000) (70375041228671238653/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3055679/1048576) (3090369/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (17345/1048576) (by norm_num) hx12
  have hc12r : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9742398839/10000000000) := cos_encl2 _ (3001/1024) (isub (-61331261/62500000) (-9742398839/10000000000) (imul_py (-9778369191/10000000000) (-611064463/625000000) pt205.1 hd12.1 (by norm_num)) (imul_px (-34632569/10000000000) (34632569/10000000000) pt205.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (563857179/2500000000) := sin_encl2 _ (3001/1024) (iadd (96582243/500000000) (563857179/2500000000) (imul_nn (2093393569/10000000000) (2093680007/10000000000) pt205.2 hd12.1 (by norm_num)) (imul_nx (-161748709/10000000000) (161748709/10000000000) pt205.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9742398839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (563857179/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2672502727/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1301129769/5000000000) := imul_px (-2672502727/10000000000) (-1301129769/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (515955191/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (76781289/1250000000) := imul_nn (515955191/10000000000) (76781289/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-551789623/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (365917361/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2026318973/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2534616469/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp165 rp166 h1 h2
  have hx13r : (36286338559995094053/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264193075269348003/204800000000000000) := imul_nn (36286338559995094053/1024000000000000000) (7264193075269348003/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4214719/1048576) (4250689/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (17985/1048576) (by norm_num) hx13
  have hc13r : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6120223001/10000000000) := cos_encl2 _ (8267/2048) (isub (-1597197369/2500000000) (-6120223001/10000000000) (imul_py (-6254966269/10000000000) (-6107467/9765625) pt208.1 hd13.1 (by norm_num)) (imul_nx (-133823207/10000000000) (133823207/10000000000) pt208.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1538767383/2000000000) := sin_encl2 _ (8267/2048) (iadd (-7909552843/10000000000) (-1538767383/2000000000) (imul_py (-1950567177/2500000000) (-156022421/200000000) pt208.2 hd13.1 (by norm_num)) (imul_nx (-21456827/2000000000) (21456827/2000000000) pt208.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6120223001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1538767383/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-66741987/400000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1566695631/10000000000) := imul_px (-66741987/400000000) (-1566695631/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-41314499/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1969519849/10000000000) := imul_px (-41314499/200000000) (-1969519849/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1110169649/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-120077827/1000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (496728249/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3099713089/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp167 rp168 h1 h2
  have hx14r : (466684300525672313/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9342592829007380099/256000000000000000) := imul_nn (466684300525672313/12800000000000000) (9342592829007380099/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5288479/1048576) (5325281/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (18401/1048576) (by norm_num) hx14
  have hc14r : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (358118519/1000000000) := cos_encl2 _ (10365/2048) (isub (3250803751/10000000000) (358118519/1000000000) (imul_nn (3415731459/10000000000) (1708128741/5000000000) pt211.1 hd14.1 (by norm_num)) (imul_nx (-41231927/2500000000) (41231927/2500000000) pt211.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373478529/400000000) := sin_encl2 _ (10365/2048) (iadd (-2364577789/2500000000) (-373478529/400000000) (imul_py (-587397547/625000000) (-9396913629/10000000000) pt211.2 hd14.1 (by norm_num)) (imul_px (-14987601/2500000000) (14987601/2500000000) pt211.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (358118519/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-373478529/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (800036781/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (89970607/1000000000) := imul_nn (800036781/10000000000) (89970607/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-594056123/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1148933399/5000000000) := imul_px (-594056123/2500000000) (-1148933399/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1420302517/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-1505361/50000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-48663937/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (801846291/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp169 rp170 h1 h2
  have hx15r : (38310786194979680837/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299588631818128939/8000000000000000) := imul_nn (38310786194979680837/1024000000000000000) (299588631818128939/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3143965/524288) (3162851/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (9443/524288) (by norm_num) hx15
  have hc15r : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9689388493/10000000000) := cos_encl2 _ (6159/1024) (isub (959225019/1000000000) (9689388493/10000000000) (imul_nn (301251169/312500000) (385664051/400000000) pt214.1 hd15.1 (by norm_num)) (imul_nx (-23893609/5000000000) (23893609/5000000000) pt214.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239562081/5000000000) := sin_encl2 _ (6159/1024) (iadd (-353358259/1250000000) (-1239562081/5000000000) (imul_py (-2653210293/10000000000) (-2652779941/10000000000) pt214.2 hd15.1 (by norm_num)) (imul_px (-173655779/10000000000) (173655779/10000000000) pt214.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9689388493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1239562081/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (455147069/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1173968337/5000000000) := imul_nn (455147069/2000000000) (1173968337/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-68500737/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-147041371/2500000000) := imul_px (-68500737/1000000000) (-147041371/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (213858207/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1023432237/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-537159433/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (213680807/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp171 rp172 h1 h2
  have hx16r : (19611906326756448887/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19630621300644546249/512000000000000000) := imul_nn (19611906326756448887/512000000000000000) (19630621300644546249/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (634511/1048576) (673137/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (19313/1048576) (by norm_num) hx16
  have hc16r : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4112869691/5000000000) := cos_encl2 _ (1277/2048) (isub (4004635069/5000000000) (4112869691/5000000000) (imul_nn (8116816267/10000000000) (8118193253/10000000000) pt217.1 hd16.1 (by norm_num)) (imul_px (-107546129/10000000000) (107546129/10000000000) pt217.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5988610531/10000000000) := sin_encl2 _ (1277/2048) (iadd (2844286643/5000000000) (5988610531/10000000000) (imul_nn (5838096703/10000000000) (2919543557/5000000000) pt217.2 hd16.1 (by norm_num)) (imul_px (-149523417/10000000000) (149523417/10000000000) pt217.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4112869691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5988610531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1836131973/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1927053089/10000000000) := imul_nn (1836131973/10000000000) (1927053089/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1304110251/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (43842451/312500000) := imul_nn (1304110251/10000000000) (43842451/312500000) hp16 hs16 (by norm_num)
  have hS16 : (2691564801/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3973917563/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (45958277/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1616639239/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp173 rp174 h1 h2
  have hx17r : (10020367294587497393/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80239435117041440631/2048000000000000000) := imul_nn (10020367294587497393/256000000000000000) (80239435117041440631/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (189077/131072) (194027/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (2993/2048) (2475/131072) (by norm_num) hx17
  have hc17r : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (639612781/5000000000) := cos_encl2 _ (2993/2048) (isub (451816211/5000000000) (639612781/5000000000) (imul_nn (1091331693/10000000000) (1091526291/10000000000) pt220.1 hd17.1 (by norm_num)) (imul_px (-187699271/10000000000) (187699271/10000000000) pt220.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992172207/2000000000) := sin_encl2 _ (2993/2048) (iadd (4958933427/5000000000) (1992172207/2000000000) (imul_nn (4969238937/5000000000) (1988050003/2000000000) pt220.2 hd17.1 (by norm_num)) (imul_px (-1030551/500000000) (1030551/500000000) pt220.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (639612781/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1992172207/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (200592881/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (3629061/125000000) := imul_nn (200592881/10000000000) (3629061/125000000) hp17 hc17 (by norm_num)
  have hi17 : (2201618091/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2260653527/10000000000) := imul_nn (2201618091/10000000000) (2260653527/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1446078841/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4264242443/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (607852369/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1938646383/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp268 rp269 h1 h2
  have hx18r : (5111261157367966741/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4092910927770131813/102400000000000000) := imul_nn (5111261157367966741/128000000000000000) (4092910927770131813/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2340631/1048576) (2381033/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4611/2048) (20201/1048576) (by norm_num) hx18
  have hc18r : (-6442846769/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3071119737/5000000000) := cos_encl2 _ (4611/2048) (isub (-6442846769/10000000000) (-3071119737/5000000000) (imul_py (-6293127041/10000000000) (-3145979601/5000000000) pt223.1 hd18.1 (by norm_num)) (imul_px (-9357483/625000000) (9357483/625000000) pt223.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (191221037/250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (986595007/1250000000) := sin_encl2 _ (4611/2048) (iadd (191221037/250000000) (986595007/1250000000) (imul_nn (7770079673/10000000000) (7771521863/10000000000) pt223.2 hd18.1 (by norm_num)) (imul_nx (-121238193/10000000000) (121238193/10000000000) pt223.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6442846769/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3071119737/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (191221037/250000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (986595007/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-283825463/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-66135237/500000000) := imul_px (-283825463/2000000000) (-66135237/500000000) hp18 hc18 (by norm_num)
  have hi18 : (65885799/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (10865569/62500000) := imul_nn (65885799/400000000) (10865569/62500000) hp18 hs18 (by norm_num)
  have hS18 : (1473030367/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2941537703/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4078554451/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2807891903/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-700913281/5000000000) (-86310373/1250000000) hM hS18 (by norm_num)
  have e2 := imul_nn (14086745561/2500000000) (3106340101/400000000) hT hI18 (by norm_num)
  have e3 := icmul (-2554429167/1000000000) (-595217133/250000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (7350216003/2500000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (53159334221/10000000000) := iadd (7350216003/2500000000) (53159334221/10000000000) (iadd (27472577841/5000000000) (76968019541/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10175273731/5000000000) (10169346837/2500000000) hT hS18 (by norm_num)
  have f2 := imul_py (-2676271971/10000000000) (-955911199/5000000000) hM hI18 (by norm_num)
  have f3 := icmul (592972191/200000000) (97790121/31250000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-451523443/500000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (13705049769/10000000000) := isub (-451523443/500000000) (13705049769/10000000000) (isub (1113118493/500000000) (43353659319/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (310008923/5000000000) (338151431/5000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (22756015587/10000000000) (12020460143/5000000000) hT hi18 (by norm_num)
  have hY := iadd (23376033433/10000000000) (6179305787/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4906140709/2500000000) (-4568433583/2500000000) hT hr18 (by norm_num)
  have v2 := imul_py (-828499637/10000000000) (-772099207/10000000000) hM hi18 (by norm_num)
  have hYI := isub (-18852463629/10000000000) (-3489046939/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-957418595553/5000000000) (-1911114587783/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3237991333/5000000000) (8642883301/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (126392016197/5000000000) (33967472021/1250000000) hw hr18 (by norm_num)
  have g2 := imul_nn (106668823/1000000000) (751278759/5000000000) hwi hi18 (by norm_num)
  have hZ := iadd (15865670039/625000000) (136621166843/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-613267589/5000000000) (-53536331/625000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-16644636499/500000000) (-314788278991/10000000000) hw hi18 (by norm_num)
  have hZI := isub (313561743813/10000000000) (83009037171/2500000000) g3 g4 (by norm_num)
  have hPR2 : (3643497451/2000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (4273632831/1000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (571911613/5000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (24668485977/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3643497451/2000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (571911613/5000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (67/128) (17/32) (28321/2048) (3695417/16777216) (3643497451/2000000000) (571911613/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

end RB2_H_c23
end EM

#print axioms EM.RB2_H_c23.tile0
#print axioms EM.RB2_H_c23.tile1
#print axioms EM.RB2_H_c23.tile2
#print axioms EM.RB2_H_c23.tile3
#print axioms EM.RB2_H_c23.tile4
#print axioms EM.RB2_H_c23.tile5
#print axioms EM.RB2_H_c23.tile6
#print axioms EM.RB2_H_c23.tile7
#print axioms EM.RB2_H_c23.tile8
#print axioms EM.RB2_H_c23.tile9
