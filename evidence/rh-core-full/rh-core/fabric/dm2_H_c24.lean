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
namespace RB2_H_c24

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

theorem pt0 : ((-2466026187/2500000000) ≤ Real.cos (1693/512) ∧ Real.cos (1693/512) ≤ (-9864104747/10000000000)) ∧ ((-1642996507/10000000000) ≤ Real.sin (1693/512) ∧ Real.sin (1693/512) ≤ (-821498253/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-8735771031/10000000000) ≤ Real.cos (5393/2048) ∧ Real.cos (5393/2048) ≤ (-873577103/1000000000)) ∧ ((4866857763/10000000000) ≤ Real.sin (5393/2048) ∧ Real.sin (5393/2048) ≤ (1216714441/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9460170247/10000000000) ≤ Real.cos (169/512) ∧ Real.cos (169/512) ≤ (1182521281/1250000000)) ∧ ((3241169369/10000000000) ≤ Real.sin (169/512) ∧ Real.sin (169/512) ≤ (324116937/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9621837349/10000000000) ≤ Real.cos (6999/2048) ∧ Real.cos (6999/2048) ≤ (-2405459337/2500000000)) ∧ ((-340501607/1250000000) ≤ Real.sin (6999/2048) ∧ Real.sin (6999/2048) ≤ (-544802571/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((235416977/250000000) ≤ Real.cos (12165/2048) ∧ Real.cos (12165/2048) ≤ (9416679081/10000000000)) ∧ ((-3365435349/10000000000) ≤ Real.sin (12165/2048) ∧ Real.sin (12165/2048) ≤ (-841358837/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1085069647/5000000000) ≤ Real.cos (3665/2048) ∧ Real.cos (3665/2048) ≤ (-2170139293/10000000000)) ∧ ((9761685071/10000000000) ≤ Real.sin (3665/2048) ∧ Real.sin (3665/2048) ≤ (610105317/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-8799088031/10000000000) ≤ Real.cos (931/256) ∧ Real.cos (931/256) ≤ (-879908803/1000000000)) ∧ ((-1187856521/2500000000) ≤ Real.sin (931/256) ∧ Real.sin (931/256) ≤ (-4751426083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((328661659/625000000) ≤ Real.cos (10785/2048) ∧ Real.cos (10785/2048) ≤ (1051717309/2000000000)) ∧ ((-8505719697/10000000000) ≤ Real.sin (10785/2048) ∧ Real.sin (10785/2048) ≤ (-531607481/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9043602829/10000000000) ≤ Real.cos (903/2048) ∧ Real.cos (903/2048) ≤ (904360283/1000000000)) ∧ ((266731137/625000000) ≤ Real.sin (903/2048) ∧ Real.sin (903/2048) ≤ (4267698193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1873670299/10000000000) ≤ Real.cos (3603/2048) ∧ Real.cos (3603/2048) ≤ (-936835149/5000000000)) ∧ ((1964579951/2000000000) ≤ Real.sin (3603/2048) ∧ Real.sin (3603/2048) ≤ (2455724939/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9841619151/10000000000) ≤ Real.cos (6069/2048) ∧ Real.cos (6069/2048) ≤ (-196832383/200000000)) ∧ ((1772718953/10000000000) ≤ Real.sin (6069/2048) ∧ Real.sin (6069/2048) ≤ (886359477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1196937151/2000000000) ≤ Real.cos (8337/2048) ∧ Real.cos (8337/2048) ≤ (-2992342877/5000000000)) ∧ ((-1602292563/2000000000) ≤ Real.sin (8337/2048) ∧ Real.sin (8337/2048) ≤ (-4005731407/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1872244789/5000000000) ≤ Real.cos (10437/2048) ∧ Real.cos (10437/2048) ≤ (3744489579/10000000000)) ∧ ((-9272475279/10000000000) ≤ Real.sin (10437/2048) ∧ Real.sin (10437/2048) ≤ (-4636237639/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9730029351/10000000000) ≤ Real.cos (12391/2048) ∧ Real.cos (12391/2048) ≤ (1216253669/1250000000)) ∧ ((-576981847/2500000000) ≤ Real.sin (12391/2048) ∧ Real.sin (12391/2048) ≤ (-2307927387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 67 128 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 66 128 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((7898964223/10000000000) ≤ Real.cos (169/256) ∧ Real.cos (169/256) ≤ (30855329/39062500)) ∧ ((6132402807/10000000000) ≤ Real.sin (169/256) ∧ Real.sin (169/256) ≤ (766550351/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 67 128 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 66 128 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((717112839/10000000000) ≤ Real.cos (1535/1024) ∧ Real.cos (1535/1024) ≤ (17927821/250000000)) ∧ ((2493563579/2500000000) ≤ Real.sin (1535/1024) ∧ Real.sin (1535/1024) ≤ (9974254317/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 67 128 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 66 128 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-263379101/400000000) ≤ Real.cos (4689/2048) ∧ Real.cos (4689/2048) ≤ (-1646119381/2500000000)) ∧ ((7526264393/10000000000) ≤ Real.sin (4689/2048) ∧ Real.sin (4689/2048) ≤ (3763132197/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 67 128 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 66 128 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-62162337/62500000) ≤ Real.cos (6221/2048) ∧ Real.cos (6221/2048) ≤ (-9945973919/10000000000)) ∧ ((1038076483/10000000000) ≤ Real.sin (6221/2048) ∧ Real.sin (6221/2048) ≤ (259519121/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 67 128 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 66 128 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-8219523239/10000000000) ≤ Real.cos (7675/2048) ∧ Real.cos (7675/2048) ≤ (-4109761619/5000000000)) ∧ ((-5695562987/10000000000) ≤ Real.sin (7675/2048) ∧ Real.sin (7675/2048) ≤ (-2847781493/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (67/128) 67 128 (3497129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 66 128 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp57 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp58 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp60 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp61 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp63 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp64 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp66 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp67 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp69 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp72 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp75 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp78 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 68 128 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 67 128 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 68 128 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 67 128 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 68 128 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 67 128 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (17/32) 68 128 (3510603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((19:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (898075/4194304) :=
  rpow_hi 19 (by norm_num) (67/128) 67 128 (898075/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-4952668733/5000000000) ≤ Real.cos (1679/512) ∧ Real.cos (1679/512) ≤ (-1981067493/2000000000)) ∧ ((-1372694323/10000000000) ≤ Real.sin (1679/512) ∧ Real.sin (1679/512) ≤ (-686347161/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 35 64 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 34 64 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((-2129022723/2500000000) ≤ Real.cos (663/256) ∧ Real.cos (663/256) ≤ (-8516090891/10000000000)) ∧ ((131044353/250000000) ≤ Real.sin (663/256) ∧ Real.sin (663/256) ≤ (5241774121/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 35 64 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 34 64 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((9623190511/10000000000) ≤ Real.cos (141/512) ∧ Real.cos (141/512) ≤ (601449407/625000000)) ∧ ((543845727/2000000000) ≤ Real.sin (141/512) ∧ Real.sin (141/512) ≤ (679807159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 35 64 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 34 64 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-9776282443/10000000000) ≤ Real.cos (1717/512) ∧ Real.cos (1717/512) ≤ (-4888141221/5000000000)) ∧ ((-525850597/2500000000) ≤ Real.sin (1717/512) ∧ Real.sin (1717/512) ≤ (-2103402387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 35 64 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 34 64 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((9155010773/10000000000) ≤ Real.cos (3005/512) ∧ Real.cos (3005/512) ≤ (4577505387/5000000000)) ∧ ((-4023155197/10000000000) ≤ Real.sin (3005/512) ∧ Real.sin (3005/512) ≤ (-1005788799/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 35 64 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 34 64 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-1411332377/10000000000) ≤ Real.cos (3507/2048) ∧ Real.cos (3507/2048) ≤ (-176416547/1250000000)) ∧ ((4949953053/5000000000) ≤ Real.sin (3507/2048) ∧ Real.sin (3507/2048) ≤ (9899906107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 35 64 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 34 64 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((-9158827981/10000000000) ≤ Real.cos (455/128) ∧ Real.cos (455/128) ≤ (-457941399/500000000)) ∧ ((-2007228813/5000000000) ≤ Real.sin (455/128) ∧ Real.sin (455/128) ≤ (-32115661/80000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 35 64 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 34 64 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((4500400959/10000000000) ≤ Real.cos (10607/2048) ∧ Real.cos (10607/2048) ≤ (14063753/31250000)) ∧ ((-4465041747/5000000000) ≤ Real.sin (10607/2048) ∧ Real.sin (10607/2048) ≤ (-8930083493/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 35 64 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 34 64 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((9174869/9765625) ≤ Real.cos (179/512) ∧ Real.cos (179/512) ≤ (9395065857/10000000000)) ∧ ((856327097/2500000000) ≤ Real.sin (179/512) ∧ Real.sin (179/512) ≤ (3425308389/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 35 64 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 34 64 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-468085831/5000000000) ≤ Real.cos (3409/2048) ∧ Real.cos (3409/2048) ≤ (-936171661/10000000000)) ∧ ((4978041347/5000000000) ≤ Real.sin (3409/2048) ∧ Real.sin (3409/2048) ≤ (1991216539/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 35 64 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 34 64 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-1923844259/2000000000) ≤ Real.cos (5867/2048) ∧ Real.cos (5867/2048) ≤ (-4809610647/5000000000)) ∧ ((2733236487/10000000000) ≤ Real.sin (5867/2048) ∧ Real.sin (5867/2048) ≤ (341654561/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 35 64 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 34 64 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-6766112533/10000000000) ≤ Real.cos (8129/2048) ∧ Real.cos (8129/2048) ≤ (-1691528133/2500000000)) ∧ ((-3681702093/5000000000) ≤ Real.sin (8129/2048) ∧ Real.sin (8129/2048) ≤ (-1472680837/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 35 64 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 34 64 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((2756926837/10000000000) ≤ Real.cos (10223/2048) ∧ Real.cos (10223/2048) ≤ (1378463419/5000000000)) ∧ ((-2403114573/2500000000) ≤ Real.sin (10223/2048) ∧ Real.sin (10223/2048) ≤ (-9612458291/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 35 64 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 34 64 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((4714063503/5000000000) ≤ Real.cos (3043/512) ∧ Real.cos (3043/512) ≤ (9428127007/10000000000)) ∧ ((-3333229839/10000000000) ≤ Real.sin (3043/512) ∧ Real.sin (3043/512) ≤ (-1666614919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 35 64 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 34 64 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((68169273/80000000) ≤ Real.cos (141/256) ∧ Real.cos (141/256) ≤ (4260579563/5000000000)) ∧ ((5233531041/10000000000) ≤ Real.sin (141/256) ∧ Real.sin (141/256) ≤ (2616765521/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 35 64 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 34 64 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((1830397721/10000000000) ≤ Real.cos (355/256) ∧ Real.cos (355/256) ≤ (915198861/5000000000)) ∧ ((9831055089/10000000000) ≤ Real.sin (355/256) ∧ Real.sin (355/256) ≤ (983105509/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (35/64) 35 64 (3563017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 34 64 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((-710434989/1250000000) ≤ Real.cos (4455/2048) ∧ Real.cos (4455/2048) ≤ (-5683479911/10000000000)) ∧ ((8227882843/10000000000) ≤ Real.sin (4455/2048) ∧ Real.sin (4455/2048) ≤ (2056970711/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (35/64) 35 64 (3453365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((18:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1806453/8388608) :=
  rpow_hi 18 (by norm_num) (17/32) 34 64 (1806453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((-2439631219/2500000000) ≤ Real.cos (5983/2048) ∧ Real.cos (5983/2048) ≤ (-78068199/80000000)) ∧ ((2184305897/10000000000) ≤ Real.sin (5983/2048) ∧ Real.sin (5983/2048) ≤ (1092152949/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (35/64) 35 64 (1676375/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((19:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (219413/1048576) :=
  rpow_hi 19 (by norm_num) (17/32) 34 64 (219413/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-4946088211/5000000000) ≤ Real.cos (6735/2048) ∧ Real.cos (6735/2048) ≤ (-9892176421/10000000000)) ∧ ((-5720817/39062500) ≤ Real.sin (6735/2048) ∧ Real.sin (6735/2048) ≤ (-1464529151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 69 128 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 68 128 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-4294729493/5000000000) ≤ Real.cos (5333/2048) ∧ Real.cos (5333/2048) ≤ (-1717891797/2000000000)) ∧ ((2560331733/5000000000) ≤ Real.sin (5333/2048) ∧ Real.sin (5333/2048) ≤ (5120663467/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 69 128 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 68 128 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((1196562007/1250000000) ≤ Real.cos (601/2048) ∧ Real.cos (601/2048) ≤ (9572496057/10000000000)) ∧ ((180789493/625000000) ≤ Real.sin (601/2048) ∧ Real.sin (601/2048) ≤ (2892631889/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 69 128 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 68 128 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((-486441973/500000000) ≤ Real.cos (27/8) ∧ Real.cos (27/8) ≤ (-9728839459/10000000000)) ∧ ((-3700701/16000000) ≤ Real.sin (27/8) ∧ Real.sin (27/8) ≤ (-578234531/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 69 128 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 68 128 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((9246780457/10000000000) ≤ Real.cos (3017/512) ∧ Real.cos (3017/512) ≤ (4623390229/5000000000)) ∧ ((-1903749667/5000000000) ≤ Real.sin (3017/512) ∧ Real.sin (3017/512) ≤ (-3807499333/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 69 128 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 68 128 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((-831107633/5000000000) ≤ Real.cos (3559/2048) ∧ Real.cos (3559/2048) ≤ (-332443053/2000000000)) ∧ ((4930442181/5000000000) ≤ Real.sin (3559/2048) ∧ Real.sin (3559/2048) ≤ (9860884363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 69 128 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 68 128 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((-9045647607/10000000000) ≤ Real.cos (917/256) ∧ Real.cos (917/256) ≤ (-4522823803/5000000000)) ∧ ((-85267249/200000000) ≤ Real.sin (917/256) ∧ Real.sin (917/256) ≤ (-4263362449/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 69 128 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 68 128 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((95201117/200000000) ≤ Real.cos (10667/2048) ∧ Real.cos (10667/2048) ≤ (4760055851/10000000000)) ∧ ((-1099302821/1250000000) ≤ Real.sin (10667/2048) ∧ Real.sin (10667/2048) ≤ (-8794422567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 69 128 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 68 128 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((2321770241/2500000000) ≤ Real.cos (389/1024) ∧ Real.cos (389/1024) ≤ (1857416193/2000000000)) ∧ ((3708116389/10000000000) ≤ Real.sin (389/1024) ∧ Real.sin (389/1024) ≤ (370811639/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 69 128 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 68 128 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((-250327219/2000000000) ≤ Real.cos (1737/1024) ∧ Real.cos (1737/1024) ≤ (-625818047/5000000000)) ∧ ((198427223/200000000) ≤ Real.sin (1737/1024) ∧ Real.sin (1737/1024) ≤ (9921361151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 69 128 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 68 128 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((-9704654757/10000000000) ≤ Real.cos (5935/2048) ∧ Real.cos (5935/2048) ≤ (-2426163689/2500000000)) ∧ ((96496019/400000000) ≤ Real.sin (5935/2048) ∧ Real.sin (5935/2048) ≤ (603100119/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 69 128 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 68 128 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt180 : ((-6514236241/10000000000) ≤ Real.cos (4099/1024) ∧ Real.cos (4099/1024) ≤ (-81427953/125000000)) ∧ ((-7587142163/10000000000) ≤ Real.sin (4099/1024) ∧ Real.sin (4099/1024) ≤ (-3793571081/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp181 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 69 128 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 68 128 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt183 : ((1544223963/5000000000) ≤ Real.cos (5147/1024) ∧ Real.cos (5147/1024) ≤ (3088447927/10000000000)) ∧ ((-2377781127/2500000000) ≤ Real.sin (5147/1024) ∧ Real.sin (5147/1024) ≤ (-9511124507/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp184 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (69/128) 69 128 (252793/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 68 128 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt186 : ((4770462263/5000000000) ≤ Real.cos (12245/2048) ∧ Real.cos (12245/2048) ≤ (9540924527/10000000000)) ∧ ((-599024513/2000000000) ≤ Real.sin (12245/2048) ∧ Real.sin (12245/2048) ≤ (-748780641/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp187 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (69/128) 69 128 (3897023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 68 128 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt189 : ((8326536151/10000000000) ≤ Real.cos (601/1024) ∧ Real.cos (601/1024) ≤ (1040817019/1250000000)) ∧ ((1384485367/2500000000) ≤ Real.sin (601/1024) ∧ Real.sin (601/1024) ≤ (5537941469/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp190 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (69/128) 69 128 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 68 128 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 70 128 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 69 128 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 70 128 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 69 128 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 70 128 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 69 128 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 70 128 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 69 128 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 70 128 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 69 128 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 70 128 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 69 128 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 70 128 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (((16:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 16 (by norm_num) (69/128) 69 128 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 36 64 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 35 64 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 36 64 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 35 64 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 36 64 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 35 64 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 36 64 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 35 64 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 36 64 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 35 64 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 36 64 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 35 64 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 36 64 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 35 64 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 36 64 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp237 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 35 64 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 36 64 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp239 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 35 64 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp240 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 36 64 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 35 64 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 36 64 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp243 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 35 64 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 36 64 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 35 64 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp246 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 36 64 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 35 64 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 36 64 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 35 64 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 36 64 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 35 64 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 36 64 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 35 64 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 36 64 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (((18:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1726685/8388608) :=
  rpow_hi 18 (by norm_num) (35/64) 35 64 (1726685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt256 : ((145956661/1000000000) ≤ Real.cos (2917/2048) ∧ Real.cos (2917/2048) ≤ (1459566611/10000000000)) ∧ ((197858197/200000000) ≤ Real.sin (2917/2048) ∧ Real.sin (2917/2048) ≤ (9892909851/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt257 : ((-1498162309/2500000000) ≤ Real.cos (4533/2048) ∧ Real.cos (4533/2048) ≤ (-1198529847/2000000000)) ∧ ((40027539/50000000) ≤ Real.sin (4533/2048) ∧ Real.sin (4533/2048) ≤ (8005507801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt258 : ((-4917751289/5000000000) ≤ Real.cos (3031/1024) ∧ Real.cos (3031/1024) ≤ (-9835502577/10000000000)) ∧ ((1806346879/10000000000) ≤ Real.sin (3031/1024) ∧ Real.sin (3031/1024) ≤ (2822417/15625000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp259 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (9/16) 36 64 (3201995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((19:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3352755/16777216) :=
  rpow_hi 19 (by norm_num) (35/64) 35 64 (3352755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt261 : ((-216096997/250000000) ≤ Real.cos (7513/2048) ∧ Real.cos (7513/2048) ≤ (-8643879879/10000000000)) ∧ ((-5028254233/10000000000) ≤ Real.sin (7513/2048) ∧ Real.sin (7513/2048) ≤ (-628531779/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp262 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 20 (by norm_num) (9/16) 36 64 (1555465/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (((20:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1630007/8388608) :=
  rpow_hi 20 (by norm_num) (35/64) 35 64 (1630007/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt264 : ((-3617122281/10000000000) ≤ Real.cos (8893/2048) ∧ Real.cos (8893/2048) ≤ (-90428057/250000000)) ∧ ((-4661448981/5000000000) ≤ Real.sin (8893/2048) ∧ Real.sin (8893/2048) ≤ (-9322897961/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp265 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 21 (by norm_num) (9/16) 36 64 (3026713/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((21:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (793545/4194304) :=
  rpow_hi 21 (by norm_num) (35/64) 35 64 (793545/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt267 : ((-9878922679/10000000000) ≤ Real.cos (6753/2048) ∧ Real.cos (6753/2048) ≤ (-4939461339/5000000000)) ∧ ((-193926803/1250000000) ≤ Real.sin (6753/2048) ∧ Real.sin (6753/2048) ≤ (-1551414423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt268 : ((-8663544489/10000000000) ≤ Real.cos (5363/2048) ∧ Real.cos (5363/2048) ≤ (-1082943061/1250000000)) ∧ ((998859287/2000000000) ≤ Real.sin (5363/2048) ∧ Real.sin (5363/2048) ≤ (1248574109/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt269 : ((951717951/1000000000) ≤ Real.cos (639/2048) ∧ Real.cos (639/2048) ≤ (9517179511/10000000000)) ∧ ((3069738451/10000000000) ≤ Real.sin (639/2048) ∧ Real.sin (639/2048) ≤ (767434613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((-967813603/1000000000) ≤ Real.cos (6955/2048) ∧ Real.cos (6955/2048) ≤ (-9678136029/10000000000)) ∧ ((-629170237/2500000000) ≤ Real.sin (6955/2048) ∧ Real.sin (6955/2048) ≤ (-2516680947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((1866694193/2000000000) ≤ Real.cos (3029/512) ∧ Real.cos (3029/512) ≤ (4666735483/5000000000)) ∧ ((-897438011/2500000000) ≤ Real.sin (3029/512) ∧ Real.sin (3029/512) ≤ (-3589752043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((-479204777/2500000000) ≤ Real.cos (903/512) ∧ Real.cos (903/512) ≤ (-1916819107/10000000000)) ∧ ((981457103/1000000000) ≤ Real.sin (903/512) ∧ Real.sin (903/512) ≤ (9814571031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((-22314261/25000000) ≤ Real.cos (231/64) ∧ Real.cos (231/64) ≤ (-8925704399/10000000000)) ∧ ((-2254539919/5000000000) ≤ Real.sin (231/64) ∧ Real.sin (231/64) ≤ (-4509079837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((2505700311/5000000000) ≤ Real.cos (5363/1024) ∧ Real.cos (5363/1024) ≤ (5011400623/10000000000)) ∧ ((-8653661873/10000000000) ≤ Real.sin (5363/1024) ∧ Real.sin (5363/1024) ≤ (-540853867/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((9168637161/10000000000) ≤ Real.cos (841/2048) ∧ Real.cos (841/2048) ≤ (4584318581/5000000000)) ∧ ((3992003581/10000000000) ≤ Real.sin (841/2048) ∧ Real.sin (841/2048) ≤ (1996001791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((-782919919/5000000000) ≤ Real.cos (3539/2048) ∧ Real.cos (3539/2048) ≤ (-1565839837/10000000000)) ∧ ((395065859/400000000) ≤ Real.sin (3539/2048) ∧ Real.sin (3539/2048) ≤ (2469161619/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt277 : ((-9778369191/10000000000) ≤ Real.cos (3001/1024) ∧ Real.cos (3001/1024) ≤ (-977836919/1000000000)) ∧ ((1046840003/5000000000) ≤ Real.sin (3001/1024) ∧ Real.sin (3001/1024) ≤ (2093680007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((-6254966269/10000000000) ≤ Real.cos (8267/2048) ∧ Real.cos (8267/2048) ≤ (-1563741567/2500000000)) ∧ ((-1950567177/2500000000) ≤ Real.sin (8267/2048) ∧ Real.sin (8267/2048) ≤ (-7802268707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt279 : ((3416257481/10000000000) ≤ Real.cos (10365/2048) ∧ Real.cos (10365/2048) ≤ (1708128741/5000000000)) ∧ ((-587397547/625000000) ≤ Real.sin (10365/2048) ∧ Real.sin (10365/2048) ≤ (-9398360751/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt280 : ((4820800637/5000000000) ≤ Real.cos (6159/1024) ∧ Real.cos (6159/1024) ≤ (385664051/400000000)) ∧ ((-2653210293/10000000000) ≤ Real.sin (6159/1024) ∧ Real.sin (6159/1024) ≤ (-663302573/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt281 : ((2029548313/2500000000) ≤ Real.cos (1277/2048) ∧ Real.cos (1277/2048) ≤ (8118193253/10000000000)) ∧ ((5839087113/10000000000) ≤ Real.sin (1277/2048) ∧ Real.sin (1277/2048) ≤ (2919543557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt282 : ((109152629/1000000000) ≤ Real.cos (2993/2048) ∧ Real.cos (2993/2048) ≤ (1091526291/10000000000)) ∧ ((4970125007/5000000000) ≤ Real.sin (2993/2048) ∧ Real.sin (2993/2048) ≤ (1988050003/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp283 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (69/128) 69 128 (3642761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 68 128 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (35/64) 70 128 (3563017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((17:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1821383/8388608) :=
  rpow_hi 17 (by norm_num) (69/128) 69 128 (1821383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (69/128) 69 128 (441529/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((18:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1806453/8388608) :=
  rpow_hi 18 (by norm_num) (17/32) 68 128 (1806453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (69/128) 69 128 (3430769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((19:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (219413/1048576) :=
  rpow_hi 19 (by norm_num) (17/32) 68 128 (219413/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (28321/2048) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28321/2048) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9815310650305917747/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (9815310650305917747/1024000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462463/1048576) (3472065/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1693/512) (4801/1048576) (by norm_num) hx2
  have hc2r : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232059843/1250000000) := cos_encl2 _ (1693/512) (isub (-9871627357/10000000000) (-1232059843/1250000000) (imul_py (-2466026187/2500000000) (-9864001353/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-7522609/10000000000) (7522609/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399453897/2500000000) := sin_encl2 _ (1693/512) (iadd (-1688160203/10000000000) (-399453897/2500000000) (imul_py (-1642996507/10000000000) (-410744821/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2822731/625000000) (2822731/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232059843/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-399453897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3452552363/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3428635417/5000000000) := imul_px (-3452552363/5000000000) (-3428635417/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1180851199/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-555809763/5000000000) := imul_px (-1180851199/10000000000) (-555809763/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1547447637/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1571364583/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1180851199/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-555809763/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15556899313671574069/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (15556899313671574069/1024000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688367/262144) (692241/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5393/2048) (1937/262144) (by norm_num) hx3
  have hc3r : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2174892751/2500000000) := cos_encl2 _ (5393/2048) (isub (-8771732577/10000000000) (-2174892751/2500000000) (imul_py (-8735771031/10000000000) (-174710651/200000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-17980773/5000000000) (17980773/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (38526617/78125000) := sin_encl2 _ (5393/2048) (iadd (4802175689/10000000000) (38526617/78125000) (imul_nn (4866724901/10000000000) (1216714441/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-16137303/2500000000) (16137303/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2174892751/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (38526617/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4978171513/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-979004251/2000000000) := imul_px (-4978171513/10000000000) (-979004251/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2702058763/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2798693361/10000000000) := imul_nn (2702058763/10000000000) (2798693361/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1883276239/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1752292089/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (380301891/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (337414767/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19630621300625004759/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (19630621300625004759/1024000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (336491/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/512) (9621/1048576) (by norm_num) hx4
  have hc4r : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186238619/1250000000) := cos_encl2 _ (169/512) (isub (1886006667/2000000000) (1186238619/1250000000) (imul_nn (9459772039/10000000000) (1182521281/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1858669/625000000) (1858669/625000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831992319/2500000000) := sin_encl2 _ (169/512) (iadd (394279129/1250000000) (831992319/2500000000) (imul_nn (1620516469/5000000000) (324116937/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-43399953/5000000000) (43399953/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1186238619/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (831992319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4564280281/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4643281341/10000000000) := imul_nn (4564280281/10000000000) (4643281341/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (763348501/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1628329389/10000000000) := imul_nn (763348501/5000000000) (1628329389/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1340502021/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (722747313/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1523952283/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (414425403/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45580891118019722607/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (45580891118019722607/2048000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786111/524288) (1797377/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6999/2048) (5633/524288) (by norm_num) hx5
  have hc5r : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592014943/10000000000) := cos_encl2 _ (6999/2048) (isub (-4825552201/5000000000) (-9592014943/10000000000) (imul_py (-9621837349/10000000000) (-2405320499/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-29267053/10000000000) (29267053/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2620477697/10000000000) := sin_encl2 _ (6999/2048) (iadd (-282739079/1000000000) (-2620477697/10000000000) (imul_py (-340501607/1250000000) (-2723855631/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-51688967/5000000000) (51688967/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592014943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2620477697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-65764389/156250000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4130880093/10000000000) := imul_px (-65764389/156250000) (-4130880093/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1233046881/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1128530263/10000000000) := imul_px (-1233046881/10000000000) (-1128530263/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-763958427/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1239890841/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (362971537/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2186872961/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50744419927981293841/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (50744419927981293841/2048000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1553987/262144) (1560253/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12165/2048) (3133/262144) (by norm_num) hx6
  have hc6r : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728450451/5000000000) := cos_encl2 _ (12165/2048) (isub (9375784733/10000000000) (4728450451/5000000000) (imul_nn (4708003277/5000000000) (9416679081/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-40221821/10000000000) (40221821/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-406581507/1250000000) := sin_encl2 _ (12165/2048) (iadd (-1738989143/5000000000) (-406581507/1250000000) (imul_py (-3365435349/10000000000) (-3365194993/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-112542937/10000000000) (112542937/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4728450451/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-406581507/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (734047041/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3754177293/10000000000) := imul_nn (734047041/2000000000) (3754177293/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-690339639/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-636639941/5000000000) := imul_px (-690339639/5000000000) (-636639941/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2142318351/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (628571613/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (434178407/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (913593079/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55110121331369067659/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (55110121331369067659/2048000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1862789/1048576) (1890171/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3665/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2042498379/10000000000) := cos_encl2 _ (3665/2048) (isub (-1148797613/5000000000) (-2042498379/10000000000) (imul_py (-1085069647/5000000000) (-2169954311/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-31863983/2500000000) (31863983/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (195800401/200000000) := sin_encl2 _ (3665/2048) (iadd (2433129503/2500000000) (195800401/200000000) (imul_nn (976085299/1000000000) (610105317/625000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-14167489/5000000000) (14167489/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2042498379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (195800401/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-842403259/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-184393459/2500000000) := imul_px (-842403259/10000000000) (-184393459/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3514544113/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (358946811/1000000000) := imul_nn (3514544113/10000000000) (358946811/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (324978773/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (222089077/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (98718063/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4503061189/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58891863901888155221/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (58891863901888155221/2048000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3798955/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (931/256) (14421/1048576) (by norm_num) hx8
  have hc8r : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8732909819/10000000000) := cos_encl2 _ (931/256) (isub (-8864434097/10000000000) (-8732909819/10000000000) (imul_py (-8799088031/10000000000) (-1759651177/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-32673033/5000000000) (32673033/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185198537/400000000) := sin_encl2 _ (931/256) (iadd (-4872439391/10000000000) (-185198537/400000000) (imul_py (-1187856521/2500000000) (-1187744183/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-121013307/10000000000) (121013307/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8732909819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185198537/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1516929673/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2940679079/10000000000) := imul_px (-1516929673/5000000000) (-2940679079/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-833798053/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-9744201/62500000) := imul_px (-833798053/5000000000) (-9744201/62500000) hp8 hs8 (by norm_num)
  have hS8 : (-866972127/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1163966463/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1140563207/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2943989029/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15556899313678144541/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (15556899313678144541/512000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5506519/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10785/2048) (15401/1048576) (by norm_num) hx9
  have hc9r : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1345878657/2500000000) := cos_encl2 _ (10785/2048) (isub (5133091259/10000000000) (1345878657/2500000000) (imul_nn (2629009671/5000000000) (1051717309/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-124928083/10000000000) (124928083/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4213783281/5000000000) := sin_encl2 _ (10785/2048) (iadd (-2145738847/2500000000) (-4213783281/5000000000) (imul_py (-8505719697/10000000000) (-8504802253/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-77235691/10000000000) (77235691/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1345878657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4213783281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (25392911/156250000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (346788603/2000000000) := imul_nn (25392911/156250000) (346788603/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-172776947/625000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2668183353/10000000000) := imul_px (-172776947/625000000) (-2668183353/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-2175959/200000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (71247069/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-241652369/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (68951419/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6521151241865786831/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (6521151241865786831/204800000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13947/32768) (14949/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (903/2048) (501/32768) (by norm_num) hx10
  have hc10r : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108852977/10000000000) := cos_encl2 _ (903/2048) (isub (2244323913/2500000000) (9108852977/10000000000) (imul_nn (9042545799/10000000000) (904360283/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-65250147/10000000000) (65250147/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (440596861/1000000000) := sin_encl2 _ (903/2048) (iadd (12902903/31250000) (440596861/1000000000) (imul_nn (4267199377/10000000000) (4267698193/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-138270417/10000000000) (138270417/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9108852977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (440596861/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2689724639/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (555736469/2000000000) := imul_nn (2689724639/10000000000) (555736469/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (154635683/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1344053661/10000000000) := imul_nn (154635683/1250000000) (1344053661/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2580926689/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3348658897/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (376890363/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1619859337/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33955396010448064157/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (33955396010448064157/1024000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1827977/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3603/2048) (16759/1048576) (by norm_num) hx11
  have hc11r : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-429108809/2500000000) := cos_encl2 _ (3603/2048) (isub (-2030666051/10000000000) (-429108809/2500000000) (imul_py (-1873670299/10000000000) (-468357747/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19624469/1250000000) (19624469/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2463211483/2500000000) := sin_encl2 _ (3603/2048) (iadd (305990593/312500000) (2463211483/2500000000) (imul_nn (306926411/312500000) (2455724939/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-467909/156250000) (467909/156250000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-429108809/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2463211483/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-147438413/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-489241379/10000000000) := imul_px (-147438413/2500000000) (-489241379/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1395480649/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2861500473/10000000000) := imul_nn (1395480649/5000000000) (2861500473/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1991173037/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1429708759/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (443092753/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (448135981/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70375041228619411223/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (70375041228619411223/2048000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1545015/524288) (1562313/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6069/2048) (8649/524288) (by norm_num) hx12
  have hc12r : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811036063/10000000000) := cos_encl2 _ (6069/2048) (isub (-987086309/1000000000) (-9811036063/10000000000) (imul_py (-9841619151/10000000000) (-4920140001/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-29243939/10000000000) (29243939/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1935072783/10000000000) := sin_encl2 _ (6069/2048) (iadd (161012391/1000000000) (1935072783/10000000000) (imul_nn (1772477739/10000000000) (886359477/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-162353829/10000000000) (162353829/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9811036063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1935072783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1370479357/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1335982229/5000000000) := imul_px (-1370479357/5000000000) (-1335982229/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (438505559/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (16791701/312500000) := imul_nn (438505559/10000000000) (16791701/312500000) hp12 hs12 (by norm_num)
  have hS12 : (-749785677/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (9372653/500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3983247583/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2509347121/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72641930752641624279/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (72641930752641624279/2048000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2125339/524288) (2143205/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8337/2048) (8933/524288) (by norm_num) hx13
  have hc13r : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-584731499/1000000000) := cos_encl2 _ (8337/2048) (isub (-3060593913/5000000000) (-584731499/1000000000) (imul_py (-1196937151/2000000000) (-5983817061/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-136502071/10000000000) (136502071/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3954165393/5000000000) := sin_encl2 _ (8337/2048) (iadd (-4056715979/5000000000) (-3954165393/5000000000) (imul_py (-1602292563/2000000000) (-8010299929/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-101969143/10000000000) (101969143/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-584731499/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3954165393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-407754629/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1527131927/10000000000) := imul_px (-407754629/2500000000) (-1527131927/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-432372217/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-206540343/1000000000) := imul_px (-432372217/2000000000) (-206540343/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2380804193/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1339678867/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (910693249/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (738322703/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (934259282900089459/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2337874911873708653/64000000000000000) := imul_nn (934259282900089459/25600000000000000) (2337874911873708653/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2662635/524288) (2681109/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10437/2048) (9237/524288) (by norm_num) hx14
  have hc14r : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (244240857/625000000) := cos_encl2 _ (10437/2048) (isub (3580544299/10000000000) (244240857/625000000) (imul_nn (233994277/625000000) (3744489579/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-163364133/10000000000) (163364133/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9205065099/10000000000) := sin_encl2 _ (10437/2048) (iadd (-291826449/312500000) (-9205065099/10000000000) (imul_py (-9272475279/10000000000) (-2317759047/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-65971089/10000000000) (65971089/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (244240857/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9205065099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (89954399/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1002227539/10000000000) := imul_nn (89954399/1000000000) (1002227539/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1197492129/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1156299197/5000000000) := imul_px (-1197492129/5000000000) (-1156299197/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1481260203/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-5272677/156250000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1792493/31250000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (320346209/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76694689745389095991/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74968561621944133/2000000000000000) := imul_nn (76694689745389095991/2048000000000000000) (74968561621944133/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3162623/524288) (3181569/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12391/2048) (9473/524288) (by norm_num) hx15
  have hc15r : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442932427/2500000000) := cos_encl2 _ (12391/2048) (isub (9686740743/10000000000) (2442932427/2500000000) (imul_nn (9728441099/10000000000) (1216253669/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-10425089/2500000000) (10425089/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131745437/10000000000) := sin_encl2 _ (12391/2048) (iadd (-248373261/1000000000) (-2131745437/10000000000) (imul_py (-576981847/2500000000) (-2307550659/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-87902611/5000000000) (87902611/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2442932427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2131745437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1173646091/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2418520017/10000000000) := imul_nn (1173646091/5000000000) (2418520017/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-614728121/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-51656481/1000000000) := imul_px (-614728121/10000000000) (-51656481/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (866031979/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2081068689/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1188325881/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (15515951/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39261242601263122141/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4912334068629917703/128000000000000000) := imul_nn (39261242601263122141/1024000000000000000) (4912334068629917703/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (336491/524288) (355733/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (169/256) (9621/524288) (by norm_num) hx16
  have hc16r : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8011497503/10000000000) := cos_encl2 _ (169/256) (isub (7785100977/10000000000) (8011497503/10000000000) (imul_nn (493602141/625000000) (30855329/39062500) pt42.1 hd16.1 (by norm_num)) (imul_px (-112533279/10000000000) (112533279/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6277353551/10000000000) := sin_encl2 _ (169/256) (iadd (5986419537/10000000000) (6277353551/10000000000) (imul_nn (153284257/250000000) (766550351/1250000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-144950743/10000000000) (144950743/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8011497503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6277353551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (11398887/62500000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1917960377/10000000000) := imul_nn (11398887/62500000) (1917960377/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (8765271/62500000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (150280461/1000000000) := imul_nn (8765271/62500000) (150280461/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (2689853899/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1999514533/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (214117479/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (813466109/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20059858779247367899/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20078982969332745657/512000000000000000) := imul_nn (20059858779247367899/512000000000000000) (20078982969332745657/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (776101/524288) (795739/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1535/1024) (9819/524288) (by norm_num) hx17
  have hc17r : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (903913231/10000000000) := cos_encl2 _ (1535/1024) (isub (106037337/2000000000) (903913231/10000000000) (imul_nn (179246769/2500000000) (17927821/250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-186800391/10000000000) (186800391/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987684591/10000000000) := sin_encl2 _ (1535/1024) (iadd (9959074819/10000000000) (9987684591/10000000000) (imul_nn (9972505093/10000000000) (9974254317/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-6715137/5000000000) (6715137/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (903913231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9987684591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (7520477/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (10486891/500000000) := imul_nn (7520477/625000000) (10486891/500000000) hp17 hc17 (by norm_num)
  have hi17 : (226024517/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2317473753/10000000000) := imul_nn (226024517/1000000000) (2317473753/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2810181531/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2104383443/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2474362649/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3944405971/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10232277319418829863/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1024203232410823211/25600000000000000) := imul_nn (10232277319418829863/256000000000000000) (1024203232410823211/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2380547/1048576) (2420989/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4689/2048) (20221/1048576) (by norm_num) hx18
  have hc18r : (-6729615877/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3219057423/5000000000) := cos_encl2 _ (4689/2048) (isub (-6729615877/10000000000) (-3219057423/5000000000) (imul_py (-263379101/400000000) (-3291626599/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-9071147/625000000) (9071147/625000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (29591553/40000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3826620547/5000000000) := sin_encl2 _ (4689/2048) (iadd (29591553/40000000) (3826620547/5000000000) (imul_nn (150497299/200000000) (3763132197/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1269767/100000000) (1269767/100000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6729615877/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3219057423/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (29591553/40000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3826620547/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1516144847/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-709041561/5000000000) := imul_px (-1516144847/10000000000) (-709041561/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (814743191/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (862116223/5000000000) := imul_nn (814743191/5000000000) (862116223/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (323509171/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (697670941/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4103849031/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5668638417/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (83389456328946097179/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2608404880669863779/64000000000000000) := imul_nn (83389456328946097179/2048000000000000000) (2608404880669863779/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1582287/524288) (1602865/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6221/2048) (10289/524288) (by norm_num) hx19
  have hc19r : (-9966345871/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396947469/400000000) := cos_encl2 _ (6221/2048) (isub (-9966345871/10000000000) (-396947469/400000000) (imul_py (-62162337/62500000) (-2486014669/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_px (-20371951/10000000000) (20371951/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (842689731/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1233263339/10000000000) := sin_encl2 _ (6221/2048) (iadd (842689731/10000000000) (1233263339/10000000000) (imul_nn (518938293/5000000000) (259519121/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-39037371/2000000000) (39037371/2000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9966345871/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-396947469/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (842689731/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (1233263339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-272953667/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-531208667/2500000000) := imul_px (-272953667/1250000000) (-531208667/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (180434591/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (67552091/2500000000) := imul_nn (180434591/10000000000) (67552091/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-222398163/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (83231137/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2142141811/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5938846781/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (84842133719295900729/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (21230754622683484169/512000000000000000) := imul_nn (84842133719295900729/2048000000000000000) (21230754622683484169/512000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (244299/65536) (246901/65536) hx20r (by norm_num)
  have hd20 := dtrig _ (7675/2048) (1301/65536) (by norm_num) hx20
  have hc20r : (-8332589759/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-506552319/625000000) := cos_encl2 _ (7675/2048) (isub (-8332589759/10000000000) (-506552319/625000000) (imul_py (-8219523239/10000000000) (-1027237953/1250000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-2826663/250000000) (2826663/250000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-585873437/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2765634661/5000000000) := sin_encl2 _ (7675/2048) (iadd (-585873437/1000000000) (-2765634661/5000000000) (imul_py (-5695562987/10000000000) (-1138888141/2000000000) pt54.2 hd20.1 (by norm_num)) (imul_nx (-163171383/10000000000) (163171383/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-8332589759/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-506552319/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-585873437/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2765634661/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-889010123/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-844706919/5000000000) := imul_px (-889010123/5000000000) (-844706919/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-312536337/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-576483081/5000000000) := imul_px (-312536337/2500000000) (-576483081/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1333806449/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-511782371/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1517069137/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (4785880619/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (121948143/2500000000) (646062499/5000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (1311185151/312500000) (66245187397/10000000000) hT hI20 (by norm_num)
  have e3 := icmul (-889010123/250000000) (-844706919/250000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (1721328121/2500000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (6749807127/2000000000) := iadd (1721328121/2500000000) (6749807127/2000000000) (iadd (10611429351/2500000000) (13507462479/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9231138969/2500000000) (-2830896197/2000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-92726437/400000000) (-1445956521/10000000000) hM hI20 (by norm_num)
  have f3 := icmul (-312536337/125000000) (-576483081/250000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (-2483855223/2000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (131665869/100000000) := isub (-2483855223/2000000000) (131665869/100000000) (isub (-7095719871/2000000000) (-591816003/500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (402555641/5000000000) (861228557/10000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-4326064493/2500000000) (-797196159/500000000) hT hi20 (by norm_num)
  have hY := iadd (-1649914669/1000000000) (-15082694623/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4922199017/2000000000) (-23362250637/10000000000) hT hr20 (by norm_num)
  have v2 := imul_nx (137365109/2500000000) (605539153/10000000000) hM hi20 (by norm_num)
  have hYI := isub (-12608267119/5000000000) (-23911711073/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1918488807679/10000000000) (-1914762728213/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (86428833/200000000) (3244171143/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (40435333119/1250000000) (170555597089/5000000000) hw hr20 (by norm_num)
  have g2 := imul_px (-811137093/10000000000) (-498247599/10000000000) hwi hi20 (by norm_num)
  have hZ := iadd (322671527859/10000000000) (340612946579/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-230728079/2000000000) (-182517583/2500000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (55191415847/2500000000) (239838985811/10000000000) hw hi20 (by norm_num)
  have hZI := isub (-120496313103/5000000000) (-5537393343/250000000) g3 g4 (by norm_num)
  have hPR2 : (7885562247/5000000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (43417829591/10000000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-733778261/5000000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (24851955129/10000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7885562247/5000000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 20 σ t (33/64) (67/128) (7087/512) (3579947/16777216) (7885562247/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (28321/2048) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28321/2048) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp57 rp58 h1 h2
  have hx2r : (9815310650305917747/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (9815310650305917747/1024000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462463/1048576) (3472065/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1693/512) (4801/1048576) (by norm_num) hx2
  have hc2r : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232059843/1250000000) := cos_encl2 _ (1693/512) (isub (-9871627357/10000000000) (-1232059843/1250000000) (imul_py (-2466026187/2500000000) (-9864001353/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-7522609/10000000000) (7522609/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399453897/2500000000) := sin_encl2 _ (1693/512) (iadd (-1688160203/10000000000) (-399453897/2500000000) (imul_py (-1642996507/10000000000) (-410744821/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2822731/625000000) (2822731/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232059843/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-399453897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-137356257/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3410118847/5000000000) := imul_px (-137356257/200000000) (-3410118847/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-234894773/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-138202019/1250000000) := imul_px (-234894773/2000000000) (-138202019/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (62643743/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1589881153/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-234894773/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-138202019/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp59 rp60 h1 h2
  have hx3r : (15556899313671574069/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (15556899313671574069/1024000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688367/262144) (692241/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5393/2048) (1937/262144) (by norm_num) hx3
  have hc3r : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2174892751/2500000000) := cos_encl2 _ (5393/2048) (isub (-8771732577/10000000000) (-2174892751/2500000000) (imul_py (-8735771031/10000000000) (-174710651/200000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-17980773/5000000000) (17980773/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (38526617/78125000) := sin_encl2 _ (5393/2048) (iadd (4802175689/10000000000) (38526617/78125000) (imul_nn (4866724901/10000000000) (1216714441/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-16137303/2500000000) (16137303/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2174892751/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (38526617/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2467813651/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-242659371/500000000) := imul_px (-2467813651/5000000000) (-242659371/500000000) hp3 hc3 (by norm_num)
  have hi3 : (1339483213/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1387387651/5000000000) := imul_nn (1339483213/5000000000) (1387387651/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-225430019/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-836712557/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1504492561/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (33383183/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (19630621300625004759/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (19630621300625004759/1024000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (336491/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/512) (9621/1048576) (by norm_num) hx4
  have hc4r : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186238619/1250000000) := cos_encl2 _ (169/512) (isub (1886006667/2000000000) (1186238619/1250000000) (imul_nn (9459772039/10000000000) (1182521281/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1858669/625000000) (1858669/625000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831992319/2500000000) := sin_encl2 _ (169/512) (iadd (394279129/1250000000) (831992319/2500000000) (imul_nn (1620516469/5000000000) (324116937/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-43399953/5000000000) (43399953/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1186238619/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (831992319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2257557/5000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (287078989/625000000) := imul_nn (2257557/5000000) (287078989/625000000) hp4 hc4 (by norm_num)
  have hi4 : (1510251471/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1610788993/10000000000) := imul_nn (1510251471/10000000000) (1610788993/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (338959231/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (291983871/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (94210751/312500000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3279948143/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp63 rp64 h1 h2
  have hx5r : (45580891118019722607/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (45580891118019722607/2048000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786111/524288) (1797377/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6999/2048) (5633/524288) (by norm_num) hx5
  have hc5r : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592014943/10000000000) := cos_encl2 _ (6999/2048) (isub (-4825552201/5000000000) (-9592014943/10000000000) (imul_py (-9621837349/10000000000) (-2405320499/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-29267053/10000000000) (29267053/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2620477697/10000000000) := sin_encl2 _ (6999/2048) (iadd (-282739079/1000000000) (-2620477697/10000000000) (imul_py (-340501607/1250000000) (-2723855631/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-51688967/5000000000) (51688967/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592014943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2620477697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1039082583/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4079264431/10000000000) := imul_px (-1039082583/2500000000) (-4079264431/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-304409983/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-139303649/1250000000) := imul_px (-304409983/2500000000) (-139303649/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-361164121/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1159425721/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (17971041/100000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2165518951/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp65 rp66 h1 h2
  have hx6r : (50744419927981293841/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (50744419927981293841/2048000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1553987/262144) (1560253/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12165/2048) (3133/262144) (by norm_num) hx6
  have hc6r : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728450451/5000000000) := cos_encl2 _ (12165/2048) (isub (9375784733/10000000000) (4728450451/5000000000) (imul_nn (4708003277/5000000000) (9416679081/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-40221821/10000000000) (40221821/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-406581507/1250000000) := sin_encl2 _ (12165/2048) (iadd (-1738989143/5000000000) (-406581507/1250000000) (imul_py (-3365435349/10000000000) (-3365194993/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-112542937/10000000000) (112542937/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4728450451/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-406581507/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (723843399/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3701991677/10000000000) := imul_nn (723843399/2000000000) (3701991677/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-680743449/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1255580619/10000000000) := imul_px (-680743449/5000000000) (-1255580619/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2174560511/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (635641489/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (217808601/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (227484583/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp67 rp68 h1 h2
  have hx7r : (55110121331369067659/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (55110121331369067659/2048000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1862789/1048576) (1890171/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3665/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2042498379/10000000000) := cos_encl2 _ (3665/2048) (isub (-1148797613/5000000000) (-2042498379/10000000000) (imul_py (-1085069647/5000000000) (-2169954311/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-31863983/2500000000) (31863983/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (195800401/200000000) := sin_encl2 _ (3665/2048) (iadd (2433129503/2500000000) (195800401/200000000) (imul_nn (976085299/1000000000) (610105317/625000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-14167489/5000000000) (14167489/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2042498379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (195800401/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-16593869/200000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-72644573/1000000000) := imul_px (-16593869/200000000) (-72644573/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (865379653/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (883827949/2500000000) := imul_nn (865379653/2500000000) (883827949/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (1344867061/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (908060113/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1948567907/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (277828133/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp69 rp70 h1 h2
  have hx8r : (58891863901888155221/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (58891863901888155221/2048000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3798955/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (931/256) (14421/1048576) (by norm_num) hx8
  have hc8r : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8732909819/10000000000) := cos_encl2 _ (931/256) (isub (-8864434097/10000000000) (-8732909819/10000000000) (imul_py (-8799088031/10000000000) (-1759651177/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-32673033/5000000000) (32673033/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185198537/400000000) := sin_encl2 _ (931/256) (iadd (-4872439391/10000000000) (-185198537/400000000) (imul_py (-1187856521/2500000000) (-1187744183/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-121013307/10000000000) (121013307/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8732909819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185198537/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-298497059/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1446645899/5000000000) := imul_px (-298497059/1000000000) (-1446645899/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-205090479/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1533948647/10000000000) := imul_px (-205090479/1250000000) (-1533948647/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1640103529/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-269292893/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1128205991/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2911301481/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp71 rp72 h1 h2
  have hx9r : (15556899313678144541/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (15556899313678144541/512000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5506519/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10785/2048) (15401/1048576) (by norm_num) hx9
  have hc9r : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1345878657/2500000000) := cos_encl2 _ (10785/2048) (isub (5133091259/10000000000) (1345878657/2500000000) (imul_nn (2629009671/5000000000) (1051717309/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-124928083/10000000000) (124928083/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4213783281/5000000000) := sin_encl2 _ (10785/2048) (iadd (-2145738847/2500000000) (-4213783281/5000000000) (imul_py (-8505719697/10000000000) (-8504802253/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-77235691/10000000000) (77235691/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1345878657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4213783281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (798743631/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (53263513/312500000) := imul_nn (798743631/5000000000) (53263513/312500000) hp9 hc9 (by norm_num)
  have hi9 : (-543476461/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-262277243/1000000000) := imul_px (-543476461/2000000000) (-262277243/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (-42616267/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (156815211/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-460970323/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (288529051/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp73 rp74 h1 h2
  have hx10r : (6521151241865786831/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (6521151241865786831/204800000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13947/32768) (14949/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (903/2048) (501/32768) (by norm_num) hx10
  have hc10r : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108852977/10000000000) := cos_encl2 _ (903/2048) (isub (2244323913/2500000000) (9108852977/10000000000) (imul_nn (9042545799/10000000000) (904360283/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-65250147/10000000000) (65250147/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (440596861/1000000000) := sin_encl2 _ (903/2048) (iadd (12902903/31250000) (440596861/1000000000) (imul_nn (4267199377/10000000000) (4267698193/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-138270417/10000000000) (138270417/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9108852977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (440596861/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2641771611/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (682285947/2500000000) := imul_nn (2641771611/10000000000) (682285947/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (60751521/500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (330022943/2500000000) := imul_nn (60751521/500000000) (330022943/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (162447209/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (419550579/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (754060097/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1608620823/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp75 rp76 h1 h2
  have hx11r : (33955396010448064157/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (33955396010448064157/1024000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1827977/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3603/2048) (16759/1048576) (by norm_num) hx11
  have hc11r : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-429108809/2500000000) := cos_encl2 _ (3603/2048) (isub (-2030666051/10000000000) (-429108809/2500000000) (imul_py (-1873670299/10000000000) (-468357747/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19624469/1250000000) (19624469/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2463211483/2500000000) := sin_encl2 _ (3603/2048) (iadd (305990593/312500000) (2463211483/2500000000) (imul_nn (306926411/312500000) (2455724939/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-467909/156250000) (467909/156250000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-429108809/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2463211483/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-72351033/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-96032297/2000000000) := imul_px (-72351033/1250000000) (-96032297/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1369581743/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (70209829/250000000) := imul_nn (1369581743/5000000000) (70209829/250000000) hp11 hs11 (by norm_num)
  have hS11 : (50508677/250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2876243147/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3493223583/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4417013983/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp77 rp78 h1 h2
  have hx12r : (70375041228619411223/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (70375041228619411223/2048000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1545015/524288) (1562313/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6069/2048) (8649/524288) (by norm_num) hx12
  have hc12r : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811036063/10000000000) := cos_encl2 _ (6069/2048) (isub (-987086309/1000000000) (-9811036063/10000000000) (imul_py (-9841619151/10000000000) (-4920140001/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-29243939/10000000000) (29243939/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1935072783/10000000000) := sin_encl2 _ (6069/2048) (iadd (161012391/1000000000) (1935072783/10000000000) (imul_nn (1772477739/10000000000) (886359477/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-162353829/10000000000) (162353829/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9811036063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1935072783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2688260857/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2620592997/10000000000) := imul_px (-2688260857/10000000000) (-2620592997/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (430074807/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (131750901/2500000000) := imul_nn (430074807/10000000000) (131750901/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-667913777/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (5113003/200000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (392329839/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4944017587/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp79 rp80 h1 h2
  have hx13r : (72641930752641624279/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (72641930752641624279/2048000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2125339/524288) (2143205/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8337/2048) (8933/524288) (by norm_num) hx13
  have hc13r : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-584731499/1000000000) := cos_encl2 _ (8337/2048) (isub (-3060593913/5000000000) (-584731499/1000000000) (imul_py (-1196937151/2000000000) (-5983817061/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-136502071/10000000000) (136502071/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3954165393/5000000000) := sin_encl2 _ (8337/2048) (iadd (-4056715979/5000000000) (-3954165393/5000000000) (imul_py (-1602292563/2000000000) (-8010299929/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-101969143/10000000000) (101969143/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-584731499/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3954165393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1598660591/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-374208703/2500000000) := imul_px (-1598660591/10000000000) (-374208703/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-84758869/400000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-80977097/400000000) := imul_px (-84758869/400000000) (-80977097/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-70830449/312500000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-620592331/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (360865333/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1459795081/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp81 rp82 h1 h2
  have hx14r : (934259282900089459/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2337874911873708653/64000000000000000) := imul_nn (934259282900089459/25600000000000000) (2337874911873708653/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2662635/524288) (2681109/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10437/2048) (9237/524288) (by norm_num) hx14
  have hc14r : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (244240857/625000000) := cos_encl2 _ (10437/2048) (isub (3580544299/10000000000) (244240857/625000000) (imul_nn (233994277/625000000) (3744489579/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-163364133/10000000000) (163364133/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9205065099/10000000000) := sin_encl2 _ (10437/2048) (iadd (-291826449/312500000) (-9205065099/10000000000) (imul_py (-9272475279/10000000000) (-2317759047/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-65971089/10000000000) (65971089/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (244240857/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9205065099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (220296837/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (245443863/2500000000) := imul_nn (220296837/2500000000) (245443863/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-2346110697/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1132703051/5000000000) := imul_px (-2346110697/10000000000) (-1132703051/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-69269351/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-25940921/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-16930751/312500000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (32709203/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp83 rp84 h1 h2
  have hx15r : (76694689745389095991/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74968561621944133/2000000000000000) := imul_nn (76694689745389095991/2048000000000000000) (74968561621944133/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3162623/524288) (3181569/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12391/2048) (9473/524288) (by norm_num) hx15
  have hc15r : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442932427/2500000000) := cos_encl2 _ (12391/2048) (isub (9686740743/10000000000) (2442932427/2500000000) (imul_nn (9728441099/10000000000) (1216253669/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-10425089/2500000000) (10425089/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131745437/10000000000) := sin_encl2 _ (12391/2048) (iadd (-248373261/1000000000) (-2131745437/10000000000) (imul_py (-576981847/2500000000) (-2307550659/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-87902611/5000000000) (87902611/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2442932427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2131745437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2298152973/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2367889631/10000000000) := imul_nn (2298152973/10000000000) (2367889631/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-300929563/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-63218853/1250000000) := imul_px (-300929563/5000000000) (-63218853/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (912765953/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2108480421/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-571821579/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (37108309/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp85 rp86 h1 h2
  have hx16r : (39261242601263122141/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4912334068629917703/128000000000000000) := imul_nn (39261242601263122141/1024000000000000000) (4912334068629917703/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (336491/524288) (355733/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (169/256) (9621/524288) (by norm_num) hx16
  have hc16r : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8011497503/10000000000) := cos_encl2 _ (169/256) (isub (7785100977/10000000000) (8011497503/10000000000) (imul_nn (493602141/625000000) (30855329/39062500) pt42.1 hd16.1 (by norm_num)) (imul_px (-112533279/10000000000) (112533279/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6277353551/10000000000) := sin_encl2 _ (169/256) (iadd (5986419537/10000000000) (6277353551/10000000000) (imul_nn (153284257/250000000) (766550351/1250000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-144950743/10000000000) (144950743/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8011497503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6277353551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1784741003/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (938431203/5000000000) := imul_nn (1784741003/10000000000) (938431203/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1372391757/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1470602579/10000000000) := imul_nn (1372391757/10000000000) (1470602579/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (674376739/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3985342827/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (228748599/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (323807163/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp87 rp88 h1 h2
  have hx17r : (20059858779247367899/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20078982969332745657/512000000000000000) := imul_nn (20059858779247367899/512000000000000000) (20078982969332745657/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (776101/524288) (795739/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1535/1024) (9819/524288) (by norm_num) hx17
  have hc17r : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (903913231/10000000000) := cos_encl2 _ (1535/1024) (isub (106037337/2000000000) (903913231/10000000000) (imul_nn (179246769/2500000000) (17927821/250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-186800391/10000000000) (186800391/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987684591/10000000000) := sin_encl2 _ (1535/1024) (iadd (9959074819/10000000000) (9987684591/10000000000) (imul_nn (9972505093/10000000000) (9974254317/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-6715137/5000000000) (6715137/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (903913231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9987684591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (117693513/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (102573193/5000000000) := imul_nn (117693513/10000000000) (102573193/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1105382821/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2266741231/10000000000) := imul_nn (1105382821/5000000000) (2266741231/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2815200469/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4190489213/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2439514241/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1942888523/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp89 rp90 h1 h2
  have hx18r : (10232277319418829863/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1024203232410823211/25600000000000000) := imul_nn (10232277319418829863/256000000000000000) (1024203232410823211/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2380547/1048576) (2420989/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4689/2048) (20221/1048576) (by norm_num) hx18
  have hc18r : (-6729615877/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3219057423/5000000000) := cos_encl2 _ (4689/2048) (isub (-6729615877/10000000000) (-3219057423/5000000000) (imul_py (-263379101/400000000) (-3291626599/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-9071147/625000000) (9071147/625000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (29591553/40000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3826620547/5000000000) := sin_encl2 _ (4689/2048) (iadd (29591553/40000000) (3826620547/5000000000) (imul_nn (150497299/200000000) (3763132197/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1269767/100000000) (1269767/100000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6729615877/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3219057423/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (29591553/40000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3826620547/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-148229223/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1353926/9765625) := imul_px (-148229223/1000000000) (-1353926/9765625) hp18 hc18 (by norm_num)
  have hi18 : (1593103281/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1685733631/10000000000) := imul_nn (1593103281/10000000000) (1685733631/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1332908239/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2804068989/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2016308761/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5571510677/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp91 rp92 h1 h2
  have hx19r : (83389456328946097179/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2608404880669863779/64000000000000000) := imul_nn (83389456328946097179/2048000000000000000) (2608404880669863779/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1582287/524288) (1602865/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6221/2048) (10289/524288) (by norm_num) hx19
  have hc19r : (-9966345871/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396947469/400000000) := cos_encl2 _ (6221/2048) (isub (-9966345871/10000000000) (-396947469/400000000) (imul_py (-62162337/62500000) (-2486014669/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_px (-20371951/10000000000) (20371951/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (842689731/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1233263339/10000000000) := sin_encl2 _ (6221/2048) (iadd (842689731/10000000000) (1233263339/10000000000) (imul_nn (518938293/5000000000) (259519121/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-39037371/2000000000) (39037371/2000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9966345871/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-396947469/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (842689731/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (1233263339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-533492927/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-519128507/2500000000) := imul_px (-533492927/2500000000) (-519128507/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (176331347/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (264063591/10000000000) := imul_nn (176331347/10000000000) (264063591/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-801063469/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (727554961/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4208948869/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1458893567/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-86681353/2500000000) (38175681/1000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (58203926229/10000000000) (80774833667/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-10136365613/2500000000) (-9863441633/2500000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (3462347673/2000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (8340564789/2000000000) := iadd (3462347673/2000000000) (8340564789/2000000000) (iadd (57857200817/10000000000) (81156590477/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5544078911/5000000000) (5035333993/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-2781015863/10000000000) (-986472391/5000000000) hM hI19 (by norm_num)
  have f3 := icmul (3350295593/10000000000) (5017208229/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-14132421269/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (296918383/312500000) := isub (-14132421269/10000000000) (296918383/312500000) (isub (-113940163/125000000) (12851683849/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (19467319/200000000) (1016970893/10000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (2438418007/10000000000) (3655114589/10000000000) hT hi19 (by norm_num)
  have hY := iadd (3411783957/10000000000) (2336042741/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-738450073/250000000) (-14357654733/5000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-62921403/5000000000) (-41327659/5000000000) hM hi19 (by norm_num)
  have hYI := isub (-14727673801/5000000000) (-1429473333/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-191848514557/1000000000) (-239344883263/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (259286499/400000000) (8651123047/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (3976024061/100000000) (409399302287/10000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (28575211/2500000000) (114222331/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (3107161773/78125000) (409627746949/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1846125183/10000000000) (-1346030131/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-25330103841/5000000000) (-3376320453/1000000000) hw hi19 (by norm_num)
  have hZI := isub (31917079347/10000000000) (49314177551/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3344013429/2000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (41793544893/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (302299251/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (2444535231/1000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3344013429/2000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (302299251/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (67/128) (17/32) (7087/512) (898075/4194304) (3344013429/2000000000) (302299251/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (28267/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (28267/2048) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp94 rp95 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9796595676456547339/1024000000000000000) := imul_nn (122340477368665971/12800000000000000) (9796595676456547339/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433733/1048576) (3443451/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1679/512) (4859/1048576) (by norm_num) hx2
  have hc2r : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4949435091/5000000000) := cos_encl2 _ (1679/512) (isub (-12389623/12500000) (-4949435091/5000000000) (imul_py (-4952668733/5000000000) (-2476307779/2500000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-3180467/5000000000) (3180467/5000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-663389603/5000000000) := sin_encl2 _ (1679/512) (iadd (-1418594701/10000000000) (-663389603/5000000000) (imul_py (-1372694323/10000000000) (-42896237/312500000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-22950189/5000000000) (22950189/5000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4949435091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-663389603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1371690031/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1693946763/2500000000) := imul_px (-1371690031/2000000000) (-1693946763/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-61350239/625000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-454090881/5000000000) := imul_px (-61350239/625000000) (-454090881/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (628309969/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (806053237/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-61350239/625000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-454090881/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp97 rp98 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31054473563806594733/2048000000000000000) := imul_nn (193905068949756917/12800000000000000) (31054473563806594733/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2723389/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (663/256) (7741/1048576) (by norm_num) hx3
  have hc3r : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059645249/1250000000) := cos_encl2 _ (663/256) (isub (-534674233/625000000) (-1059645249/1250000000) (imul_py (-2129022723/2500000000) (-2128964707/2500000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-9674209/2500000000) (9674209/2500000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (21218573/40000000) := sin_encl2 _ (663/256) (iadd (5178762153/10000000000) (21218573/40000000) (imul_nn (2620815641/5000000000) (5241774121/10000000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-62869129/10000000000) (62869129/10000000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1059645249/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (21218573/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1193105107/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-464862691/1000000000) := imul_px (-1193105107/2500000000) (-464862691/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (5546643/19531250) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1479638573/5000000000) := imul_nn (5546643/19531250) (1479638573/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1630870583/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-712206981/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (116142337/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (256386923/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp100 rp101 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1959319135290054413/102400000000000000) := imul_nn (244680954737496087/12800000000000000) (1959319135290054413/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (279069/1048576) (298467/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (141/512) (9699/1048576) (by norm_num) hx4
  have hc4r : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9648342527/10000000000) := cos_encl2 _ (141/512) (isub (9597626831/10000000000) (9648342527/10000000000) (imul_nn (4811389423/5000000000) (601449407/625000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-5030403/2000000000) (5030403/2000000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808240139/10000000000) := sin_encl2 _ (141/512) (iadd (2630100807/10000000000) (2808240139/10000000000) (imul_nn (271911231/1000000000) (679807159/2500000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-89011503/10000000000) (89011503/10000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9648342527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2808240139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1124222197/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4619643643/10000000000) := imul_nn (1124222197/2500000000) (4619643643/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (308078003/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1344590397/10000000000) := imul_nn (308078003/2500000000) (1344590397/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (573203641/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3195229681/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (772647351/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3395685781/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp103 rp104 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4549398147079986233/204800000000000000) := imul_nn (568131583088907951/25600000000000000) (4549398147079986233/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3505101/1048576) (3527731/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1717/512) (11315/1048576) (by norm_num) hx5
  have hc5r : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-975301581/1000000000) := cos_encl2 _ (1717/512) (isub (-979897989/1000000000) (-975301581/1000000000) (imul_py (-9776282443/10000000000) (-9775713257/10000000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-22697447/10000000000) (22697447/10000000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499446443/2500000000) := sin_encl2 _ (1717/512) (iadd (-110444827/500000000) (-499446443/2500000000) (imul_py (-525850597/2500000000) (-525819981/2500000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-13186769/1250000000) (13186769/1250000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-975301581/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-499446443/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-520910601/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1011182503/2500000000) := imul_px (-520910601/1250000000) (-1011182503/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-234848451/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-828513377/10000000000) := imul_px (-234848451/2500000000) (-828513377/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1301266603/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-849500331/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (5377989/25000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (641793101/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp106 rp107 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10129532983338917663/409600000000000000) := imul_nn (632491092637173713/25600000000000000) (10129532983338917663/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6166839/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3005/512) (12599/1048576) (by norm_num) hx6
  have hc6r : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9203350363/10000000000) := cos_encl2 _ (3005/512) (isub (284562823/312500000) (9203350363/10000000000) (imul_nn (366173997/400000000) (4577505387/5000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-48339589/10000000000) (48339589/10000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-782572839/2000000000) := sin_encl2 _ (3005/512) (iadd (-4133155789/10000000000) (-782572839/2000000000) (imul_py (-4023155197/10000000000) (-4022864787/10000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-6875037/625000000) (6875037/625000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9203350363/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-782572839/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3418034863/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (710531411/2000000000) := imul_nn (3418034863/10000000000) (710531411/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1595471703/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1468733917/10000000000) := imul_px (-1595471703/10000000000) (-1468733917/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (105838413/500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (675789181/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (555723897/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1098438487/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13751260545842929617/512000000000000000) := imul_nn (686906282616195787/25600000000000000) (13751260545842929617/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1782089/1048576) (1809079/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3507/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-160475667/1250000000) := cos_encl2 _ (3507/2048) (isub (-307748507/2000000000) (-160475667/1250000000) (imul_py (-1411332377/10000000000) (-705607747/5000000000) pt108.1 hd7.1 (by norm_num)) (imul_px (-63705079/5000000000) (63705079/5000000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4959034861/5000000000) := sin_encl2 _ (3507/2048) (iadd (9880922617/10000000000) (4959034861/5000000000) (imul_nn (1237385779/1250000000) (9899906107/10000000000) pt108.2 hd7.1 (by norm_num)) (imul_nx (-3632723/2000000000) (3632723/2000000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-160475667/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4959034861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-547277733/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-55366367/1250000000) := imul_px (-547277733/10000000000) (-55366367/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (3409057577/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3527515867/10000000000) := imul_nn (3409057577/10000000000) (3527515867/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1569490527/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (565056447/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1982390737/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2312977177/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp112 rp113 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58779574058689110109/2048000000000000000) := imul_nn (734042864212652053/25600000000000000) (58779574058689110109/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3741917/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (455/128) (14557/1048576) (by norm_num) hx8
  have hc8r : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9102214141/10000000000) := cos_encl2 _ (455/128) (isub (-230363981/250000000) (-9102214141/10000000000) (imul_py (-9158827981/10000000000) (-45789727/50000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-55731259/10000000000) (55731259/10000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886922091/10000000000) := sin_encl2 _ (455/128) (iadd (-4141606311/10000000000) (-3886922091/10000000000) (imul_py (-2007228813/5000000000) (-501758847/1250000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-25429737/2000000000) (25429737/2000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9102214141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886922091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3052869343/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2919237859/10000000000) := imul_px (-3052869343/10000000000) (-2919237859/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-274430553/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1246603293/10000000000) := imul_px (-274430553/2000000000) (-1246603293/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-11588897/78125000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-659012071/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2592628709/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3379351061/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp115 rp116 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62108947127588116637/2048000000000000000) := imul_nn (193905068949838813/6400000000000000) (62108947127588116637/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2707685/524288) (2723099/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10607/2048) (7707/524288) (by norm_num) hx9
  have hc9r : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (578959077/1250000000) := cos_encl2 _ (10607/2048) (isub (4368643061/10000000000) (578959077/1250000000) (imul_nn (4499914717/10000000000) (14063753/31250000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-16408957/1250000000) (16408957/1250000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215740761/2500000000) := sin_encl2 _ (10607/2048) (iadd (-89962391/100000000) (-2215740761/2500000000) (imul_py (-4465041747/5000000000) (-178582373/200000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-33077803/5000000000) (33077803/5000000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (578959077/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2215740761/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (262739263/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (360360099/2500000000) := imul_nn (262739263/2000000000) (360360099/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2799753679/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-533036997/2000000000) := imul_px (-2799753679/10000000000) (-533036997/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-169682501/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (31297133/400000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-20712497/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (178541519/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp118 rp119 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32543586411843956223/1024000000000000000) := imul_nn (81281253782656783/2560000000000000) (32543586411843956223/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350531/1048576) (382653/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (179/512) (16061/1048576) (by norm_num) hx10
  have hc10r : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472376559/500000000) := cos_encl2 _ (179/512) (isub (9341498447/10000000000) (472376559/500000000) (imul_nn (939396377/1000000000) (9395065857/10000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-52465323/10000000000) (52465323/10000000000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3569212267/10000000000) := sin_encl2 _ (179/512) (iadd (656200541/2000000000) (3569212267/10000000000) (imul_nn (3424906583/10000000000) (3425308389/10000000000) pt117.2 hd10.1 (by norm_num)) (imul_px (-71951939/5000000000) (71951939/5000000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (472376559/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3569212267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (331475411/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (347518979/1250000000) := imul_nn (331475411/1250000000) (347518979/1250000000) hp10 hc10 (by norm_num)
  have hi10 : (11642369/125000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1050322231/10000000000) := imul_nn (11642369/125000000) (1050322231/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2482120787/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3562580157/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (14485291/200000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1764488307/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp121 rp122 h1 h2
  have hx11r : (423228515648747101/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67781305676216767221/2048000000000000000) := imul_nn (423228515648747101/12800000000000000) (67781305676216767221/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1728767/1048576) (1762049/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3409/2048) (16641/1048576) (by norm_num) hx11
  have hc11r : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-194512449/2500000000) := cos_encl2 _ (3409/2048) (isub (-547087817/5000000000) (-194512449/2500000000) (imul_py (-468085831/5000000000) (-117006721/1250000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-39500993/2500000000) (39500993/2500000000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2492734957/2500000000) := sin_encl2 _ (3409/2048) (iadd (621248237/625000000) (2492734957/2500000000) (imul_nn (398193157/400000000) (1991216539/2000000000) pt120.2 hd11.1 (by norm_num)) (imul_nx (-14857133/10000000000) (14857133/10000000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-194512449/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2492734957/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-12243551/400000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-209650301/10000000000) := imul_px (-12243551/400000000) (-209650301/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2678386511/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (278930791/1000000000) := imul_nn (2678386511/10000000000) (278930791/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (544008003/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (52389529/156250000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3402651061/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4553796217/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp124 rp125 h1 h2
  have hx12r : (877172047374833239/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70240856269582638431/2048000000000000000) := imul_nn (877172047374833239/25600000000000000) (70240856269582638431/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2986469/1048576) (3021339/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5867/2048) (17435/1048576) (by norm_num) hx12
  have hc12r : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299138913/312500000) := cos_encl2 _ (5867/2048) (isub (-9664667671/10000000000) (-299138913/312500000) (imul_py (-1923844259/2000000000) (-1202236449/1250000000) pt123.1 hd12.1 (by norm_num)) (imul_px (-5680797/1250000000) (5680797/1250000000) pt123.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893178279/10000000000) := sin_encl2 _ (5867/2048) (iadd (257291687/1000000000) (2893178279/10000000000) (imul_nn (2732858661/10000000000) (341654561/1250000000) pt123.2 hd12.1 (by norm_num)) (imul_nx (-159941791/10000000000) (159941791/10000000000) pt123.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-299138913/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2893178279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-645374977/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2459491651/10000000000) := imul_px (-645374977/2500000000) (-2459491651/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (66107117/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (772788027/10000000000) := imul_nn (66107117/1000000000) (772788027/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-50683487/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (178687641/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4063722231/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1331646061/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp127 rp128 h1 h2
  have hx13r : (905427123183591447/25600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7250342348739050881/204800000000000000) := imul_nn (905427123183591447/25600000000000000) (7250342348739050881/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (259019/65536) (261237/65536) hx13r (by norm_num)
  have hd13 := dtrig _ (8129/2048) (1109/65536) (by norm_num) hx13
  have hc13r : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-265621611/400000000) := cos_encl2 _ (8129/2048) (isub (-3445358019/5000000000) (-265621611/400000000) (imul_py (-6766112533/10000000000) (-338257189/500000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-24920701/2000000000) (24920701/2000000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7247853777/10000000000) := sin_encl2 _ (8129/2048) (iadd (-7477900323/10000000000) (-7247853777/10000000000) (imul_py (-3681702093/5000000000) (-3681174957/5000000000) pt126.2 hd13.1 (by norm_num)) (imul_nx (-114496137/10000000000) (114496137/10000000000) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-265621611/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7247853777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-110245853/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1633109759/10000000000) := imul_px (-110245853/625000000) (-1633109759/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-382849037/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1782466523/10000000000) := imul_px (-382849037/2000000000) (-1782466523/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-271175193/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-369835777/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1074738523/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3544117721/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp130 rp131 h1 h2
  have hx14r : (11644840466923187/320000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9324779192032471073/256000000000000000) := imul_nn (11644840466923187/320000000000000) (9324779192032471073/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5215823/1048576) (5252529/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10223/2048) (18353/1048576) (by norm_num) hx14
  have hc14r : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2925171627/10000000000) := cos_encl2 _ (10223/2048) (isub (2588259759/10000000000) (2925171627/10000000000) (imul_nn (689126137/2500000000) (1378463419/5000000000) pt129.1 hd14.1 (by norm_num)) (imul_nx (-168244789/10000000000) (168244789/10000000000) pt129.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9562732017/10000000000) := sin_encl2 _ (10223/2048) (iadd (-9660712189/10000000000) (-9562732017/10000000000) (imul_py (-2403114573/2500000000) (-4805492957/5000000000) pt129.2 hd14.1 (by norm_num)) (imul_px (-48253897/10000000000) (48253897/10000000000) pt129.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2925171627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9562732017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (611249853/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (179974547/2500000000) := imul_nn (611249853/10000000000) (179974547/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-2377545691/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-141147409/625000000) := imul_px (-2377545691/10000000000) (-141147409/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-1558151691/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-9886683/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-45613729/2000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (1285759177/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp133 rp134 h1 h2
  have hx15r : (955941720988748663/25600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299017402478833753/8000000000000000) := imul_nn (955941720988748663/25600000000000000) (299017402478833753/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3106649/524288) (3125415/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (3043/512) (9383/524288) (by norm_num) hx15
  have hc15r : (9366963481/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9487780663/10000000000) := cos_encl2 _ (3043/512) (isub (9366963481/10000000000) (9487780663/10000000000) (imul_nn (9426617137/10000000000) (9428127007/10000000000) pt132.1 hd15.1 (by norm_num)) (imul_nx (-7456707/1250000000) (7456707/1250000000) pt132.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-14007847/40000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1581982063/5000000000) := sin_encl2 _ (3043/512) (iadd (-14007847/40000000) (-1581982063/5000000000) (imul_py (-3333229839/10000000000) (-3332696037/10000000000) pt132.2 hd15.1 (by norm_num)) (imul_px (-168731911/10000000000) (168731911/10000000000) pt132.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9366963481/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9487780663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-14007847/40000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1581982063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (266277019/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1125476531/5000000000) := imul_nn (266277019/1250000000) (1125476531/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-830831973/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-71954241/1000000000) := imul_px (-830831973/10000000000) (-71954241/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (572064461/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (139448731/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-529450309/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (566216767/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp136 rp137 h1 h2
  have hx16r : (489361909475155613/12800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19593191352894297123/512000000000000000) := imul_nn (489361909475155613/12800000000000000) (19593191352894297123/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (558139/1048576) (596933/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (141/256) (19397/1048576) (by norm_num) hx16
  have hc16r : (842288913/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4308985593/5000000000) := cos_encl2 _ (141/256) (isub (842288913/1000000000) (4308985593/5000000000) (imul_nn (851970119/1000000000) (4260579563/5000000000) pt135.1 hd16.1 (by norm_num)) (imul_px (-4840603/500000000) (4840603/500000000) pt135.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2537503809/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5391159029/10000000000) := sin_encl2 _ (141/256) (iadd (2537503809/5000000000) (5391159029/10000000000) (imul_nn (1046527121/2000000000) (2616765521/5000000000) pt135.2 hd16.1 (by norm_num)) (imul_px (-157627987/10000000000) (157627987/10000000000) pt135.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (842288913/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4308985593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2537503809/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5391159029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (924544141/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (987839887/5000000000) := imul_nn (924544141/5000000000) (987839887/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (111412331/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (308982347/2500000000) := imul_nn (111412331/1000000000) (308982347/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2421152743/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (420685947/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (13805673/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (360429231/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp139 rp140 h1 h2
  have hx17r : (250031077612878107/6400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80086441596462356637/2048000000000000000) := imul_nn (250031077612878107/6400000000000000) (80086441596462356637/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1434277/1048576) (1473883/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (355/256) (19803/1048576) (by norm_num) hx17
  have hc17r : (1644405803/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2016063219/10000000000) := cos_encl2 _ (355/256) (isub (1644405803/10000000000) (2016063219/10000000000) (imul_nn (18300713/100000000) (915198861/5000000000) pt138.1 hd17.1 (by norm_num)) (imul_px (-185665497/10000000000) (185665497/10000000000) pt138.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4897366851/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9865623273/10000000000) := sin_encl2 _ (355/256) (iadd (4897366851/5000000000) (9865623273/10000000000) (imul_nn (1965860377/2000000000) (983105509/1000000000) pt138.2 hd17.1 (by norm_num)) (imul_px (-34568183/10000000000) (34568183/10000000000) pt138.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1644405803/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (2016063219/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4897366851/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9865623273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (69845269/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (2797103/62500000) := imul_nn (69845269/2000000000) (2797103/62500000) hp17 hc17 (by norm_num)
  have hi17 : (2080130737/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1095011869/5000000000) := imul_nn (2080130737/10000000000) (1095011869/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (173148693/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (93087919/200000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2135353429/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3992169893/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp142 rp143 h1 h2
  have hx18r : (127537653817126759/3200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4085106924023809751/102400000000000000) := imul_nn (127537653817126759/3200000000000000) (4085106924023809751/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (35325/16384) (35955/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (4455/2048) (315/16384) (by norm_num) hx18
  have hc18r : (-5841669799/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5524239597/10000000000) := cos_encl2 _ (4455/2048) (isub (-5841669799/10000000000) (-5524239597/10000000000) (imul_py (-710434989/1250000000) (-1420607371/2500000000) pt141.1 hd18.1 (by norm_num)) (imul_px (-158189887/10000000000) (158189887/10000000000) pt141.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (162341823/200000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8337153851/10000000000) := sin_encl2 _ (4455/2048) (iadd (162341823/200000000) (8337153851/10000000000) (imul_nn (8226362157/10000000000) (2056970711/2500000000) pt141.2 hd18.1 (by norm_num)) (imul_nx (-109271007/10000000000) (109271007/10000000000) pt141.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-5841669799/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-5524239597/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (162341823/200000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (8337153851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1257980101/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1137090663/10000000000) := imul_px (-1257980101/10000000000) (-1137090663/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (417698599/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (448843139/2500000000) := imul_nn (417698599/2500000000) (448843139/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (1512398987/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (3517305287/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (152245913/400000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5787542449/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp145 rp146 h1 h2
  have hx19r : (1039386959645421147/25600000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10403807078015385839/256000000000000000) := imul_nn (1039386959645421147/25600000000000000) (10403807078015385839/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3042901/1048576) (3083691/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (5983/2048) (20395/1048576) (by norm_num) hx19
  have hc19r : (-2450252509/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4857096921/5000000000) := cos_encl2 _ (5983/2048) (isub (-2450252509/2500000000) (-4857096921/5000000000) (imul_py (-2439631219/2500000000) (-4878339501/5000000000) pt144.1 hd19.1 (by norm_num)) (imul_px (-1062129/250000000) (1062129/250000000) pt144.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (1994087583/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2374111039/10000000000) := sin_encl2 _ (5983/2048) (iadd (1994087583/10000000000) (2374111039/10000000000) (imul_nn (545973181/2500000000) (1092152949/5000000000) pt144.2 hd19.1 (by norm_num)) (imul_nx (-189805141/10000000000) (189805141/10000000000) pt144.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2450252509/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4857096921/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (1994087583/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (2374111039/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-512711767/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-3106047/16000000) := imul_px (-512711767/2500000000) (-3106047/16000000) hp19 hc19 (by norm_num)
  have hi19 : (398497411/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (124194819/2500000000) := imul_nn (398497411/10000000000) (124194819/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-538448081/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (197003239/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1051161309/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (251372869/400000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-738762147/10000000000) (126198769/5000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (57978115949/10000000000) (86737754981/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-9741523573/2500000000) (-59014893/16000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (1827325951/1000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (25052922197/5000000000) := iadd (1827325951/1000000000) (25052922197/5000000000) (iadd (28619676901/5000000000) (86990152519/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7431792923/10000000000) (1359543593/625000000) hT hS19 (by norm_num)
  have f2 := imul_py (-2945775809/10000000000) (-119076867/625000000) hM hI19 (by norm_num)
  have f3 := icmul (7571450809/10000000000) (2359701561/2500000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-2993073859/2000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (2140877811/1250000000) := isub (-2993073859/2000000000) (2140877811/1250000000) (isub (-5526563051/10000000000) (24698473297/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (109955277/1250000000) (240333641/2500000000) hM hr19 (by norm_num)
  have u2 := imul_nn (2747452853/5000000000) (3428334911/5000000000) hT hi19 (by norm_num)
  have hY := iadd (3187273961/5000000000) (3909002193/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-14153147967/5000000000) (-26768422631/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-116432643/5000000000) (-180569139/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-5625145359/2000000000) (-5307111469/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2563476563/10000000000) (-1203613281/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-238447931111/1250000000) (-1903789672851/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4309082031/5000000000) (12939605713/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (2887334083/78125000) (48902024039/1250000000) hw hr19 (by norm_num)
  have g2 := imul_nn (171715803/5000000000) (160703199/2500000000) hwi hi19 (by norm_num)
  have hZ := iadd (36992219423/1000000000) (97964751277/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-663428811/2500000000) (-836513207/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-18952958493/2000000000) (-75865525571/10000000000) hw hi19 (by norm_num)
  have hZI := isub (73211810327/10000000000) (93091766051/10000000000) g3 g4 (by norm_num)
  have hPR2 : (15986723081/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (1215931257/250000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-86030387/625000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (15799091553/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15986723081/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 19 σ t (17/32) (35/64) (28267/2048) (219413/1048576) (15986723081/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (28267/2048) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28267/2048) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp148 rp149 h1 h2
  have hx2r : (9796595676430824369/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (9796595676430824369/1024000000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3443315/1048576) (3453325/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6735/2048) (5005/1048576) (by norm_num) hx2
  have hc2r : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885073331/10000000000) := cos_encl2 _ (6735/2048) (isub (-395966673/400000000) (-9885073331/10000000000) (imul_py (-4946088211/5000000000) (-4946031867/5000000000) pt147.1 hd2.1 (by norm_num)) (imul_nx (-6990403/10000000000) (6990403/10000000000) pt147.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354323931/2500000000) := sin_encl2 _ (6735/2048) (iadd (-302349179/2000000000) (-354323931/2500000000) (imul_py (-5720817/39062500) (-1464512467/10000000000) pt147.2 hd2.1 (by norm_num)) (imul_nx (-47216743/10000000000) (47216743/10000000000) pt147.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885073331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-354323931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1712444717/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1360616721/2000000000) := imul_px (-1712444717/2500000000) (-1360616721/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1046060267/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-975408171/10000000000) := imul_px (-1046060267/10000000000) (-975408171/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (787555283/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (639383279/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1046060267/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-975408171/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp151 rp152 h1 h2
  have hx3r : (15527236781877560263/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (15527236781877560263/1024000000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1361353/524288) (1369143/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5333/2048) (3895/524288) (by norm_num) hx3
  have hc3r : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8551179911/10000000000) := cos_encl2 _ (5333/2048) (isub (-345100041/400000000) (-8551179911/10000000000) (imul_py (-4294729493/5000000000) (-171784439/200000000) pt150.1 hd3.1 (by norm_num)) (imul_px (-38042039/10000000000) (38042039/10000000000) pt150.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2592237807/5000000000) := sin_encl2 _ (5333/2048) (iadd (5056710009/10000000000) (2592237807/5000000000) (imul_nn (1280130539/2500000000) (5120663467/10000000000) pt150.2 hd3.1 (by norm_num)) (imul_nx (-63812147/10000000000) (63812147/10000000000) pt150.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8551179911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2592237807/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4812984663/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-945927223/2000000000) := imul_px (-4812984663/10000000000) (-945927223/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (559370719/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1446119887/5000000000) := imul_nn (559370719/2000000000) (1446119887/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1662763531/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-38317993/250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (109424583/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1916831603/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp154 rp155 h1 h2
  have hx4r : (19593191352874792893/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (19593191352874792893/1024000000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (298019/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (601/2048) (9693/1048576) (by norm_num) hx4
  have hc4r : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799617723/5000000000) := cos_encl2 _ (601/2048) (isub (9545347677/10000000000) (4799617723/5000000000) (imul_nn (4786043533/5000000000) (9572496057/10000000000) pt153.1 hd4.1 (by norm_num)) (imul_px (-26739389/10000000000) (26739389/10000000000) pt153.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981119709/10000000000) := sin_encl2 _ (601/2048) (iadd (2804020479/10000000000) (2981119709/10000000000) (imul_nn (2892508299/10000000000) (2892631889/10000000000) pt153.2 hd4.1 (by norm_num)) (imul_px (-4424391/500000000) (4424391/500000000) pt153.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4799617723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981119709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4521095121/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (919226217/2000000000) := imul_nn (4521095121/10000000000) (919226217/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (53124281/400000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (356841361/2500000000) := imul_nn (53124281/400000000) (356841361/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (285833159/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (612682273/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3078900353/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3344197047/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp157 rp158 h1 h2
  have hx5r : (45493981470748331589/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (45493981470748331589/2048000000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (881931/262144) (887541/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (27/8) (2805/262144) (by norm_num) hx5
  have hc5r : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703533547/10000000000) := cos_encl2 _ (27/8) (isub (-9753588421/10000000000) (-9703533547/10000000000) (imul_py (-486441973/500000000) (-2432070627/2500000000) pt156.1 hd5.1 (by norm_num)) (imul_nx (-24748961/10000000000) (24748961/10000000000) pt156.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104352467/5000000000) := sin_encl2 _ (27/8) (iadd (-483407781/2000000000) (-1104352467/5000000000) (imul_py (-3700701/16000000) (-1156402857/5000000000) pt156.2 hd5.1 (by norm_num)) (imul_nx (-5205039/500000000) (5205039/500000000) pt156.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703533547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1104352467/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4147980841/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1018781993/2500000000) := imul_px (-4147980841/10000000000) (-1018781993/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1027912051/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-927575013/10000000000) := imul_px (-1027912051/10000000000) (-927575013/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1289649251/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1011716607/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1025494151/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1208311017/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp160 rp161 h1 h2
  have hx6r : (50647664916643029307/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (50647664916643029307/2048000000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3083205/524288) (3095611/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3017/512) (6203/524288) (by norm_num) hx6
  have hc6r : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9291828063/10000000000) := cos_encl2 _ (3017/512) (isub (9201085673/10000000000) (9291828063/10000000000) (imul_nn (4623066639/5000000000) (4623390229/5000000000) pt159.1 hd6.1 (by norm_num)) (imul_nx (-9009521/2000000000) (9009521/2000000000) pt159.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739566313/2000000000) := sin_encl2 _ (3017/512) (iadd (-489612577/1250000000) (-739566313/2000000000) (imul_py (-1903749667/5000000000) (-3807232847/10000000000) pt159.2 hd6.1 (by norm_num)) (imul_px (-54700641/5000000000) (54700641/5000000000) pt159.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9291828063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-739566313/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (43780099/125000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1793405511/5000000000) := imul_nn (43780099/125000000) (1793405511/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1511993357/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-351896369/2500000000) := imul_px (-1511993357/10000000000) (-351896369/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2212758669/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (515018883/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (107798989/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (504518279/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp163 rp164 h1 h2
  have hx7r : (55005042183320131193/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (55005042183320131193/2048000000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1808517/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3559/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-766661213/5000000000) := cos_encl2 _ (3559/2048) (isub (-895483209/5000000000) (-766661213/5000000000) (imul_py (-831107633/5000000000) (-831036789/5000000000) pt162.1 hd7.1 (by norm_num)) (imul_px (-8046947/625000000) (8046947/625000000) pt162.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9882587501/10000000000) := sin_encl2 _ (3559/2048) (iadd (9838340687/10000000000) (9882587501/10000000000) (imul_nn (394401753/400000000) (9860884363/10000000000) pt162.2 hd7.1 (by norm_num)) (imul_nx (-10851569/5000000000) (10851569/5000000000) pt162.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-766661213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9882587501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-636985083/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-537121587/10000000000) := imul_px (-636985083/10000000000) (-537121587/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (344636267/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3514896063/10000000000) := imul_nn (344636267/1000000000) (3514896063/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (787886793/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (509493207/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (797071523/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4523932621/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp166 rp167 h1 h2
  have hx8r : (58779574058637494567/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (58779574058637494567/2048000000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3741549/1048576) (3770515/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (917/256) (14483/1048576) (by norm_num) hx8
  have hc8r : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2246474733/2500000000) := cos_encl2 _ (917/256) (isub (-9104533447/10000000000) (-2246474733/2500000000) (imul_py (-9045647607/10000000000) (-2261196193/2500000000) pt165.1 hd8.1 (by norm_num)) (imul_nx (-736073/125000000) (736073/125000000) pt165.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4138016707/10000000000) := sin_encl2 _ (917/256) (iadd (-1097075381/2500000000) (-4138016707/10000000000) (imul_py (-85267249/200000000) (-4262955781/10000000000) pt165.2 hd8.1 (by norm_num)) (imul_nx (-62469537/5000000000) (62469537/5000000000) pt165.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2246474733/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4138016707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-754104193/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-732283757/2500000000) := imul_px (-754104193/2500000000) (-732283757/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-363471297/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1348870021/10000000000) := imul_px (-363471297/2500000000) (-1348870021/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-720321593/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-4455811/50000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2531472427/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (15875313/50000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp169 rp170 h1 h2
  have hx9r : (15527236781884118207/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (15527236781884118207/512000000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1361547/262144) (1369205/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10667/2048) (3829/262144) (by norm_num) hx9
  have hc9r : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1222127843/2500000000) := cos_encl2 _ (10667/2048) (isub (578886569/1250000000) (1222127843/2500000000) (imul_nn (4759548073/10000000000) (4760055851/10000000000) pt168.1 hd9.1 (by norm_num)) (imul_nx (-128455521/10000000000) (128455521/10000000000) pt168.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-545247299/625000000) := sin_encl2 _ (10667/2048) (iadd (-8863950209/10000000000) (-545247299/625000000) (imul_py (-1099302821/1250000000) (-351739377/400000000) pt168.2 hd9.1 (by norm_num)) (imul_px (-69527641/10000000000) (69527641/10000000000) pt168.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1222127843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-545247299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (708364751/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1521372159/10000000000) := imul_nn (708364751/5000000000) (1521372159/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-10775717/39062500) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1334402931/5000000000) := imul_px (-10775717/39062500) (-1334402931/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-5978421/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (630209959/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-1816889/80000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (253128369/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp172 rp173 h1 h2
  have hx10r : (6508717282363624037/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (6508717282363624037/204800000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (95547/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (389/1024) (4037/262144) (by norm_num) hx10
  have hc10r : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344185709/10000000000) := cos_encl2 _ (389/1024) (isub (9228874967/10000000000) (9344185709/10000000000) (imul_nn (9285979711/10000000000) (1857416193/2000000000) pt171.1 hd10.1 (by norm_num)) (imul_px (-7138093/1250000000) (7138093/1250000000) pt171.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925568407/5000000000) := sin_encl2 _ (389/1024) (iadd (178232813/500000000) (1925568407/5000000000) (imul_nn (926919171/2500000000) (370811639/1000000000) pt171.2 hd10.1 (by norm_num)) (imul_px (-17877553/1250000000) (17877553/1250000000) pt171.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9344185709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925568407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2667387219/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2749740067/10000000000) := imul_nn (2667387219/10000000000) (2749740067/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (257569817/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (141660621/1250000000) := imul_nn (257569817/2500000000) (141660621/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (528694707/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1689975013/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (803168143/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (819770853/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp175 rp176 h1 h2
  have hx11r : (33890652838082533439/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33923024424291173661/1024000000000000000) := imul_nn (33890652838082533439/1024000000000000000) (33923024424291173661/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (881019/524288) (897669/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1737/1024) (8325/524288) (by norm_num) hx11
  have hc11r : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093940211/10000000000) := cos_encl2 _ (1737/1024) (isub (-352293547/2500000000) (-1093940211/10000000000) (imul_py (-250327219/2000000000) (-39108697/312500000) pt174.1 hd11.1 (by norm_num)) (imul_px (-157538093/10000000000) (157538093/10000000000) pt174.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9941235477/10000000000) := sin_encl2 _ (1737/1024) (iadd (396009443/400000000) (9941235477/10000000000) (imul_nn (9920110401/10000000000) (9921361151/10000000000) pt174.2 hd11.1 (by norm_num)) (imul_nx (-9937163/5000000000) (9937163/5000000000) pt174.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1093940211/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9941235477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-197103823/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-75085767/2500000000) := imul_px (-197103823/5000000000) (-75085767/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2718125951/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (86906197/312500000) := imul_nn (2718125951/10000000000) (86906197/312500000) hp11 hs11 (by norm_num)
  have hS11 : (2249265889/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1539803479/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1760647047/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (442054001/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp178 rp179 h1 h2
  have hx12r : (70240856269530909821/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35153974374563469271/1024000000000000000) := imul_nn (70240856269530909821/2048000000000000000) (35153974374563469271/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (188833/65536) (191007/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (5935/2048) (1087/65536) (by norm_num) hx12
  have hc12r : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9663307047/10000000000) := cos_encl2 _ (5935/2048) (isub (-2436166891/2500000000) (-9663307047/10000000000) (imul_py (-9704654757/10000000000) (-4851659927/5000000000) pt177.1 hd12.1 (by norm_num)) (imul_px (-40012807/10000000000) (40012807/10000000000) pt177.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (643341207/2500000000) := sin_encl2 _ (5935/2048) (iadd (225110429/1000000000) (643341207/2500000000) (imul_nn (1206034321/5000000000) (603100119/2500000000) pt177.2 hd12.1 (by norm_num)) (imul_nx (-628767/39062500) (628767/39062500) pt177.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9663307047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (643341207/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-520573687/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2531508483/10000000000) := imul_px (-520573687/2000000000) (-2531508483/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (589724571/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (42960227/625000000) := imul_nn (589724571/10000000000) (42960227/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-176801273/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (21923939/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (822203733/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2553951821/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp181 rp182 h1 h2
  have hx13r : (72503423487338751933/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3628633856002099721/102400000000000000) := imul_nn (72503423487338751933/2048000000000000000) (3628633856002099721/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4179521/1048576) (4215231/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4099/1024) (17855/1048576) (by norm_num) hx13
  have hc13r : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399006193/625000000) := cos_encl2 _ (4099/1024) (isub (-3321714499/5000000000) (-399006193/625000000) (imul_py (-6514236241/10000000000) (-1302658369/2000000000) pt180.1 hd13.1 (by norm_num)) (imul_nx (-129192757/10000000000) (129192757/10000000000) pt180.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3737559377/5000000000) := sin_encl2 _ (4099/1024) (iadd (-7698065633/10000000000) (-3737559377/5000000000) (imul_py (-7587142163/10000000000) (-474127639/625000000) pt180.2 hd13.1 (by norm_num)) (imul_nx (-11092347/1000000000) (11092347/1000000000) pt180.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-399006193/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3737559377/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1700631383/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-200227753/1250000000) := imul_px (-1700631383/10000000000) (-200227753/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-12316279/62500000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-187556767/1000000000) := imul_px (-12316279/62500000) (-187556767/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2054233929/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1053723549/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (85616561/400000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (808083993/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp184 rp185 h1 h2
  have hx14r : (932477919202599793/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4666843005259962793/128000000000000000) := imul_nn (932477919202599793/25600000000000000) (4666843005259962793/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5252257/1048576) (5288799/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5147/1024) (18271/1048576) (by norm_num) hx14
  have hc14r : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325417531/1000000000) := cos_encl2 _ (5147/1024) (isub (2922251691/10000000000) (325417531/1000000000) (imul_nn (1543989537/5000000000) (3088447927/10000000000) pt183.1 hd14.1 (by norm_num)) (imul_nx (-165727383/10000000000) (165727383/10000000000) pt183.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4727932861/5000000000) := sin_encl2 _ (5147/1024) (iadd (-9564939427/10000000000) (-4727932861/5000000000) (imul_py (-2377781127/2500000000) (-9509680641/10000000000) pt183.2 hd14.1 (by norm_num)) (imul_px (-53814919/10000000000) (53814919/10000000000) pt183.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (325417531/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4727932861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (704502841/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (800867507/10000000000) := imul_nn (704502841/10000000000) (800867507/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1176987787/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-227964083/1000000000) := imul_px (-1176987787/5000000000) (-227964083/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-84358193/625000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-126428021/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-213561549/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (476347571/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp187 rp188 h1 h2
  have hx15r : (76548455034529627357/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149651508574240673/4000000000000000) := imul_nn (76548455034529627357/2048000000000000000) (149651508574240673/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3125307/524288) (3144133/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12245/2048) (9413/524288) (by norm_num) hx15
  have hc15r : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9594698577/10000000000) := cos_encl2 _ (12245/2048) (isub (9485612757/10000000000) (9594698577/10000000000) (imul_nn (9539386807/10000000000) (9540924527/10000000000) pt186.1 hd15.1 (by norm_num)) (imul_nx (-1075481/200000000) (1075481/200000000) pt186.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705835823/2500000000) := sin_encl2 _ (12245/2048) (iadd (-316641911/1000000000) (-705835823/2500000000) (imul_py (-599024513/2000000000) (-2994639837/10000000000) pt186.2 hd15.1 (by norm_num)) (imul_px (-34259309/2000000000) (34259309/2000000000) pt186.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9594698577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-705835823/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2203324501/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2276319079/10000000000) := imul_nn (2203324501/10000000000) (2276319079/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-751225291/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-163952019/2500000000) := imul_px (-751225291/10000000000) (-163952019/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (853593413/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2023463037/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-24119671/250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (148443533/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp190 rp191 h1 h2
  have hx16r : (39186382705762673407/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9805953163384710843/256000000000000000) := imul_nn (39186382705762673407/1024000000000000000) (9805953163384710843/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (596039/1048576) (634809/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (601/1024) (19385/1048576) (by norm_num) hx16
  have hc16r : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8428915947/10000000000) := cos_encl2 _ (601/1024) (isub (4111366741/5000000000) (8428915947/10000000000) (imul_nn (8325113277/10000000000) (1040817019/1250000000) pt189.1 hd16.1 (by norm_num)) (imul_px (-20475959/2000000000) (20475959/2000000000) pt189.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5691873949/10000000000) := sin_encl2 _ (601/1024) (iadd (5383062641/10000000000) (5691873949/10000000000) (imul_nn (5536995121/10000000000) (5537941469/10000000000) pt189.2 hd16.1 (by norm_num)) (imul_px (-481039/31250000) (481039/31250000) pt189.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8428915947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5691873949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (230584433/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (483084661/2500000000) := imul_nn (230584433/1250000000) (483084661/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (603814023/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (326217157/2500000000) := imul_nn (603814023/5000000000) (326217157/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2698268877/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3955801681/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (121420603/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (800877847/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-927141019/5000000000) (-124373331/1000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (1675877043/5000000000) (345764737/156250000) hT hI16 (by norm_num)
  have e3 := icmul (230584433/78125000) (483084661/156250000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (1938267467/625000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (25901314081/5000000000) := iadd (1938267467/625000000) (25901314081/5000000000) (iadd (93592003/625000000) (10442604929/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (37242171067/10000000000) (27325549991/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-375411491/5000000000) (-55967309/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (603814023/312500000) (326217157/156250000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (16476207637/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (9019968557/2500000000) := isub (16476207637/10000000000) (9019968557/2500000000) (isub (7470821137/2000000000) (13850480741/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-45289187/500000000) (-26571253/312500000) hM hr16 (by norm_num)
  have u2 := imul_nn (416699487/250000000) (9013660391/5000000000) hT hi16 (by norm_num)
  have hY := iadd (788109787/500000000) (8588520343/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (25460664717/10000000000) (26696088669/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-61165717/1000000000) (-139160263/2500000000) hM hi16 (by norm_num)
  have hYI := isub (26017305769/10000000000) (27307745839/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2526855469/10000000000) (-612182617/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-477796957493/2500000000) (-238433587849/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (269575119/312500000) (2698326111/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-18465310499/500000000) (-175933035719/5000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (1041748717/10000000000) (1408384437/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-368264461263/10000000000) (-350457687001/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (198911443/1250000000) (260703991/1250000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-49876980831/2000000000) (-46070254047/2000000000) hw hi16 (by norm_num)
  have hZI := isub (231942561779/10000000000) (251470536083/10000000000) g3 g4 (by norm_num)
  have hPR2 : (20505715059/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (42096229839/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1007592223/2500000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (609524093/250000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20505715059/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1007592223/2500000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (17/32) (69/128) (14147/1024) (961549/4194304) (20505715059/10000000000) (1007592223/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (28267/2048) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28267/2048) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp192 rp193 h1 h2
  have hx2r : (9796595676430824369/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (9796595676430824369/1024000000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3443315/1048576) (3453325/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6735/2048) (5005/1048576) (by norm_num) hx2
  have hc2r : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885073331/10000000000) := cos_encl2 _ (6735/2048) (isub (-395966673/400000000) (-9885073331/10000000000) (imul_py (-4946088211/5000000000) (-4946031867/5000000000) pt147.1 hd2.1 (by norm_num)) (imul_nx (-6990403/10000000000) (6990403/10000000000) pt147.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354323931/2500000000) := sin_encl2 _ (6735/2048) (iadd (-302349179/2000000000) (-354323931/2500000000) (imul_py (-5720817/39062500) (-1464512467/10000000000) pt147.2 hd2.1 (by norm_num)) (imul_nx (-47216743/10000000000) (47216743/10000000000) pt147.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885073331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-354323931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-136255719/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6766343093/10000000000) := imul_px (-136255719/200000000) (-6766343093/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1040410913/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-970140413/10000000000) := imul_px (-1040410913/10000000000) (-970140413/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (63744281/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3233656907/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1040410913/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-970140413/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp194 rp195 h1 h2
  have hx3r : (15527236781877560263/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (15527236781877560263/1024000000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1361353/524288) (1369143/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5333/2048) (3895/524288) (by norm_num) hx3
  have hc3r : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8551179911/10000000000) := cos_encl2 _ (5333/2048) (isub (-345100041/400000000) (-8551179911/10000000000) (imul_py (-4294729493/5000000000) (-171784439/200000000) pt150.1 hd3.1 (by norm_num)) (imul_px (-38042039/10000000000) (38042039/10000000000) pt150.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2592237807/5000000000) := sin_encl2 _ (5333/2048) (iadd (5056710009/10000000000) (2592237807/5000000000) (imul_nn (1280130539/2500000000) (5120663467/10000000000) pt150.2 hd3.1 (by norm_num)) (imul_nx (-63812147/10000000000) (63812147/10000000000) pt150.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8551179911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2592237807/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4771851703/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2344608083/5000000000) := imul_px (-4771851703/10000000000) (-2344608083/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2772951401/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (358440247/1250000000) := imul_nn (2772951401/10000000000) (358440247/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-1584637653/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1455559259/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (216567561/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1897381563/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp196 rp197 h1 h2
  have hx4r : (19593191352874792893/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (19593191352874792893/1024000000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (298019/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (601/2048) (9693/1048576) (by norm_num) hx4
  have hc4r : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799617723/5000000000) := cos_encl2 _ (601/2048) (isub (9545347677/10000000000) (4799617723/5000000000) (imul_nn (4786043533/5000000000) (9572496057/10000000000) pt153.1 hd4.1 (by norm_num)) (imul_px (-26739389/10000000000) (26739389/10000000000) pt153.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981119709/10000000000) := sin_encl2 _ (601/2048) (iadd (2804020479/10000000000) (2981119709/10000000000) (imul_nn (2892508299/10000000000) (2892631889/10000000000) pt153.2 hd4.1 (by norm_num)) (imul_px (-4424391/500000000) (4424391/500000000) pt153.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4799617723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981119709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2236196911/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4546621593/10000000000) := imul_nn (2236196911/5000000000) (4546621593/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (656900319/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (705994937/5000000000) := imul_nn (656900319/5000000000) (705994937/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2887756169/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1545531167/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1523170563/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3309371437/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp198 rp199 h1 h2
  have hx5r : (45493981470748331589/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (45493981470748331589/2048000000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (881931/262144) (887541/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (27/8) (2805/262144) (by norm_num) hx5
  have hc5r : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703533547/10000000000) := cos_encl2 _ (27/8) (isub (-9753588421/10000000000) (-9703533547/10000000000) (imul_py (-486441973/500000000) (-2432070627/2500000000) pt156.1 hd5.1 (by norm_num)) (imul_nx (-24748961/10000000000) (24748961/10000000000) pt156.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104352467/5000000000) := sin_encl2 _ (27/8) (iadd (-483407781/2000000000) (-1104352467/5000000000) (imul_py (-3700701/16000000) (-1156402857/5000000000) pt156.2 hd5.1 (by norm_num)) (imul_nx (-5205039/500000000) (5205039/500000000) pt156.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703533547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1104352467/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-409615209/1000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-804841787/2000000000) := imul_px (-409615209/1000000000) (-804841787/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-253767089/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-228996223/2500000000) := imul_px (-253767089/2500000000) (-228996223/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1208395921/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-933146601/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (203127277/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (478677309/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp200 rp201 h1 h2
  have hx6r : (50647664916643029307/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (50647664916643029307/2048000000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3083205/524288) (3095611/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3017/512) (6203/524288) (by norm_num) hx6
  have hc6r : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9291828063/10000000000) := cos_encl2 _ (3017/512) (isub (9201085673/10000000000) (9291828063/10000000000) (imul_nn (4623066639/5000000000) (4623390229/5000000000) pt159.1 hd6.1 (by norm_num)) (imul_nx (-9009521/2000000000) (9009521/2000000000) pt159.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739566313/2000000000) := sin_encl2 _ (3017/512) (iadd (-489612577/1250000000) (-739566313/2000000000) (imul_py (-1903749667/5000000000) (-3807232847/10000000000) pt159.2 hd6.1 (by norm_num)) (imul_px (-54700641/5000000000) (54700641/5000000000) pt159.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9291828063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-739566313/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3453722371/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1768475963/5000000000) := imul_nn (3453722371/10000000000) (1768475963/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-372743907/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-694009601/5000000000) := imul_px (-372743907/2500000000) (-694009601/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (44906529/200000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (104152213/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (270148571/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1005367343/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp202 rp203 h1 h2
  have hx7r : (55005042183320131193/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (55005042183320131193/2048000000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1808517/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3559/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-766661213/5000000000) := cos_encl2 _ (3559/2048) (isub (-895483209/5000000000) (-766661213/5000000000) (imul_py (-831107633/5000000000) (-831036789/5000000000) pt162.1 hd7.1 (by norm_num)) (imul_px (-8046947/625000000) (8046947/625000000) pt162.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9882587501/10000000000) := sin_encl2 _ (3559/2048) (iadd (9838340687/10000000000) (9882587501/10000000000) (imul_nn (394401753/400000000) (9860884363/10000000000) pt162.2 hd7.1 (by norm_num)) (imul_nx (-10851569/5000000000) (10851569/5000000000) pt162.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-766661213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9882587501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-627374601/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-529017849/10000000000) := imul_px (-627374601/10000000000) (-529017849/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3394366211/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3461865239/10000000000) := imul_nn (3394366211/10000000000) (3461865239/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1617951849/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (518696869/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3934663353/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2233616291/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp204 rp205 h1 h2
  have hx8r : (58779574058637494567/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (58779574058637494567/2048000000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3741549/1048576) (3770515/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (917/256) (14483/1048576) (by norm_num) hx8
  have hc8r : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2246474733/2500000000) := cos_encl2 _ (917/256) (isub (-9104533447/10000000000) (-2246474733/2500000000) (imul_py (-9045647607/10000000000) (-2261196193/2500000000) pt165.1 hd8.1 (by norm_num)) (imul_nx (-736073/125000000) (736073/125000000) pt165.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4138016707/10000000000) := sin_encl2 _ (917/256) (iadd (-1097075381/2500000000) (-4138016707/10000000000) (imul_py (-85267249/200000000) (-4262955781/10000000000) pt165.2 hd8.1 (by norm_num)) (imul_nx (-62469537/5000000000) (62469537/5000000000) pt165.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2246474733/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4138016707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-92744033/312500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-576386711/2000000000) := imul_px (-92744033/312500000) (-576386711/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-286091343/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1327133689/10000000000) := imul_px (-286091343/2000000000) (-1327133689/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1349857207/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-807146079/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1252103319/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3140098893/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp206 rp207 h1 h2
  have hx9r : (15527236781884118207/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (15527236781884118207/512000000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1361547/262144) (1369205/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10667/2048) (3829/262144) (by norm_num) hx9
  have hc9r : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1222127843/2500000000) := cos_encl2 _ (10667/2048) (isub (578886569/1250000000) (1222127843/2500000000) (imul_nn (4759548073/10000000000) (4760055851/10000000000) pt168.1 hd9.1 (by norm_num)) (imul_nx (-128455521/10000000000) (128455521/10000000000) pt168.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-545247299/625000000) := sin_encl2 _ (10667/2048) (iadd (-8863950209/10000000000) (-545247299/625000000) (imul_py (-1099302821/1250000000) (-351739377/400000000) pt168.2 hd9.1 (by norm_num)) (imul_px (-69527641/10000000000) (69527641/10000000000) pt168.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1222127843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-545247299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1392617601/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (93467483/625000000) := imul_nn (1392617601/10000000000) (93467483/625000000) hp9 hc9 (by norm_num)
  have hi9 : (-135581743/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-65584609/250000000) := imul_px (-135581743/500000000) (-65584609/250000000) hp9 hs9 (by norm_num)
  have hS9 : (21380197/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (688333649/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-103714111/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (516714533/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp208 rp209 h1 h2
  have hx10r : (6508717282363624037/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (6508717282363624037/204800000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (95547/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (389/1024) (4037/262144) (by norm_num) hx10
  have hc10r : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344185709/10000000000) := cos_encl2 _ (389/1024) (isub (9228874967/10000000000) (9344185709/10000000000) (imul_nn (9285979711/10000000000) (1857416193/2000000000) pt171.1 hd10.1 (by norm_num)) (imul_px (-7138093/1250000000) (7138093/1250000000) pt171.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925568407/5000000000) := sin_encl2 _ (389/1024) (iadd (178232813/500000000) (1925568407/5000000000) (imul_nn (926919171/2500000000) (370811639/1000000000) pt171.2 hd10.1 (by norm_num)) (imul_px (-17877553/1250000000) (17877553/1250000000) pt171.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9344185709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925568407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2619832473/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2700717837/10000000000) := imul_nn (2619832473/10000000000) (2700717837/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (101191123/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (55654041/500000000) := imul_nn (101191123/1000000000) (55654041/500000000) hp10 hs10 (by norm_num)
  have hS10 : (2662592867/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1694525743/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (12570047/156250000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1629795353/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp210 rp211 h1 h2
  have hx11r : (33890652838082533439/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33923024424291173661/1024000000000000000) := imul_nn (33890652838082533439/1024000000000000000) (33923024424291173661/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (881019/524288) (897669/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1737/1024) (8325/524288) (by norm_num) hx11
  have hc11r : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093940211/10000000000) := cos_encl2 _ (1737/1024) (isub (-352293547/2500000000) (-1093940211/10000000000) (imul_py (-250327219/2000000000) (-39108697/312500000) pt174.1 hd11.1 (by norm_num)) (imul_px (-157538093/10000000000) (157538093/10000000000) pt174.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9941235477/10000000000) := sin_encl2 _ (1737/1024) (iadd (396009443/400000000) (9941235477/10000000000) (imul_nn (9920110401/10000000000) (9921361151/10000000000) pt174.2 hd11.1 (by norm_num)) (imul_nx (-9937163/5000000000) (9937163/5000000000) pt174.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1093940211/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9941235477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-386891491/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-58953783/2000000000) := imul_px (-386891491/10000000000) (-58953783/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1333839739/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (341173171/1250000000) := imul_nn (1333839739/5000000000) (341173171/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (17778917/78125000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3094282571/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1736081243/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4359180721/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp212 rp213 h1 h2
  have hx12r : (70240856269530909821/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35153974374563469271/1024000000000000000) := imul_nn (70240856269530909821/2048000000000000000) (35153974374563469271/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (188833/65536) (191007/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (5935/2048) (1087/65536) (by norm_num) hx12
  have hc12r : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9663307047/10000000000) := cos_encl2 _ (5935/2048) (isub (-2436166891/2500000000) (-9663307047/10000000000) (imul_py (-9704654757/10000000000) (-4851659927/5000000000) pt177.1 hd12.1 (by norm_num)) (imul_px (-40012807/10000000000) (40012807/10000000000) pt177.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (643341207/2500000000) := sin_encl2 _ (5935/2048) (iadd (225110429/1000000000) (643341207/2500000000) (imul_nn (1206034321/5000000000) (603100119/2500000000) pt177.2 hd12.1 (by norm_num)) (imul_nx (-628767/39062500) (628767/39062500) pt177.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9663307047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (643341207/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-79775797/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-310354649/1250000000) := imul_px (-79775797/312500000) (-310354649/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (72298301/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (67414833/1000000000) := imul_nn (72298301/1250000000) (67414833/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-8660129/312500000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (611445379/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (2025274447/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5033329051/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp214 rp215 h1 h2
  have hx13r : (72503423487338751933/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3628633856002099721/102400000000000000) := imul_nn (72503423487338751933/2048000000000000000) (3628633856002099721/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4179521/1048576) (4215231/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4099/1024) (17855/1048576) (by norm_num) hx13
  have hc13r : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399006193/625000000) := cos_encl2 _ (4099/1024) (isub (-3321714499/5000000000) (-399006193/625000000) (imul_py (-6514236241/10000000000) (-1302658369/2000000000) pt180.1 hd13.1 (by norm_num)) (imul_nx (-129192757/10000000000) (129192757/10000000000) pt180.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3737559377/5000000000) := sin_encl2 _ (4099/1024) (iadd (-7698065633/10000000000) (-3737559377/5000000000) (imul_py (-7587142163/10000000000) (-474127639/625000000) pt180.2 hd13.1 (by norm_num)) (imul_nx (-11092347/1000000000) (11092347/1000000000) pt180.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-399006193/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3737559377/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1666891973/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1570043113/10000000000) := imul_px (-1666891973/10000000000) (-1570043113/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1931509137/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1838357857/10000000000) := imul_px (-1931509137/10000000000) (-1838357857/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1944016101/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-479298867/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (2119039757/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1597485597/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp216 rp217 h1 h2
  have hx14r : (932477919202599793/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4666843005259962793/128000000000000000) := imul_nn (932477919202599793/25600000000000000) (4666843005259962793/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5252257/1048576) (5288799/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5147/1024) (18271/1048576) (by norm_num) hx14
  have hc14r : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325417531/1000000000) := cos_encl2 _ (5147/1024) (isub (2922251691/10000000000) (325417531/1000000000) (imul_nn (1543989537/5000000000) (3088447927/10000000000) pt183.1 hd14.1 (by norm_num)) (imul_nx (-165727383/10000000000) (165727383/10000000000) pt183.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4727932861/5000000000) := sin_encl2 _ (5147/1024) (iadd (-9564939427/10000000000) (-4727932861/5000000000) (imul_py (-2377781127/2500000000) (-9509680641/10000000000) pt183.2 hd14.1 (by norm_num)) (imul_px (-53814919/10000000000) (53814919/10000000000) pt183.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (325417531/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4727932861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (690126217/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (156904937/2000000000) := imul_nn (690126217/10000000000) (156904937/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2305939409/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1116560367/5000000000) := imul_px (-2305939409/10000000000) (-1116560367/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-313472471/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-174073049/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-46724913/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (48092523/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp218 rp219 h1 h2
  have hx15r : (76548455034529627357/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149651508574240673/4000000000000000) := imul_nn (76548455034529627357/2048000000000000000) (149651508574240673/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3125307/524288) (3144133/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12245/2048) (9413/524288) (by norm_num) hx15
  have hc15r : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9594698577/10000000000) := cos_encl2 _ (12245/2048) (isub (9485612757/10000000000) (9594698577/10000000000) (imul_nn (9539386807/10000000000) (9540924527/10000000000) pt186.1 hd15.1 (by norm_num)) (imul_nx (-1075481/200000000) (1075481/200000000) pt186.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705835823/2500000000) := sin_encl2 _ (12245/2048) (iadd (-316641911/1000000000) (-705835823/2500000000) (imul_py (-599024513/2000000000) (-2994639837/10000000000) pt186.2 hd15.1 (by norm_num)) (imul_px (-34259309/2000000000) (34259309/2000000000) pt186.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9594698577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-705835823/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2157199133/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2228665889/10000000000) := imul_nn (2157199133/10000000000) (2228665889/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-367749451/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-6420791/100000000) := imul_px (-367749451/5000000000) (-6420791/100000000) hp15 hs15 (by norm_num)
  have hS15 : (903309249/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (51364821/250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-461199277/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (1998571/62500000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp220 rp221 h1 h2
  have hx16r : (39186382705762673407/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9805953163384710843/256000000000000000) := imul_nn (39186382705762673407/1024000000000000000) (9805953163384710843/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (596039/1048576) (634809/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (601/1024) (19385/1048576) (by norm_num) hx16
  have hc16r : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8428915947/10000000000) := cos_encl2 _ (601/1024) (isub (4111366741/5000000000) (8428915947/10000000000) (imul_nn (8325113277/10000000000) (1040817019/1250000000) pt189.1 hd16.1 (by norm_num)) (imul_px (-20475959/2000000000) (20475959/2000000000) pt189.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5691873949/10000000000) := sin_encl2 _ (601/1024) (iadd (5383062641/10000000000) (5691873949/10000000000) (imul_nn (5536995121/10000000000) (5537941469/10000000000) pt189.2 hd16.1 (by norm_num)) (imul_px (-481039/31250000) (481039/31250000) pt189.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8428915947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5691873949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1805147841/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (472733159/2500000000) := imul_nn (1805147841/10000000000) (472733159/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1181751047/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1276908001/10000000000) := imul_nn (1181751047/10000000000) (1276908001/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (270845709/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (986381369/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (259352493/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1596679361/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-36372813/200000000) (-613634809/5000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (3579646933/10000000000) (11029405723/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (1805147841/625000000) (472733159/156250000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (30643371739/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (12771616001/2500000000) := iadd (30643371739/10000000000) (12771616001/2500000000) (iadd (1761006283/10000000000) (5207885457/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3738279129/1000000000) (27254564897/5000000000) hT hS16 (by norm_num)
  have f2 := imul_py (-735969393/10000000000) (-58759549/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (1181751047/625000000) (1276908001/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (4267445593/2500000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (7267416487/2000000000) := isub (4267445593/2500000000) (7267416487/2000000000) (isub (9375077597/2500000000) (55245099187/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-435800881/5000000000) (-163591523/2000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (4077704693/2500000000) (8820516353/5000000000) hT hi16 (by norm_num)
  have hY := iadd (1543921701/1000000000) (16823075091/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (24915094737/10000000000) (26124046877/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-294287391/5000000000) (-535480943/10000000000) hM hi16 (by norm_num)
  have hYI := isub (79533049/31250000) (26712621659/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1260375977/5000000000) (-2442626953/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1911181726457/10000000000) (-1907462599277/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (269575119/250000000) (12951965333/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-361391589989/10000000000) (-344325199287/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (318570679/2500000000) (1653846817/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-360117307273/10000000000) (-34267135247/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (15206967/78125000) (489825879/2000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-61010080947/2500000000) (-11270729619/500000000) hw hi16 (by norm_num)
  have hZI := isub (56840271039/2500000000) (246489453183/10000000000) g3 g4 (by norm_num)
  have hPR2 : (20356223217/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (5197763609/1250000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (979528771/2000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (24895593831/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20356223217/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (979528771/2000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (69/128) (35/64) (14147/1024) (940945/4194304) (20356223217/10000000000) (979528771/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1765/128) ≤ t) (h4 : t ≤ (28267/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1765/128) ≤ t ∧ t ≤ (28267/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp222 rp223 h1 h2
  have hx2r : (122340477368665971/12800000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9796595676456547339/1024000000000000000) := imul_nn (122340477368665971/12800000000000000) (9796595676456547339/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3433733/1048576) (3443451/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1679/512) (4859/1048576) (by norm_num) hx2
  have hc2r : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4949435091/5000000000) := cos_encl2 _ (1679/512) (isub (-12389623/12500000) (-4949435091/5000000000) (imul_py (-4952668733/5000000000) (-2476307779/2500000000) pt93.1 hd2.1 (by norm_num)) (imul_nx (-3180467/5000000000) (3180467/5000000000) pt93.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-663389603/5000000000) := sin_encl2 _ (1679/512) (iadd (-1418594701/10000000000) (-663389603/5000000000) (imul_py (-1372694323/10000000000) (-42896237/312500000) pt93.2 hd2.1 (by norm_num)) (imul_nx (-22950189/5000000000) (22950189/5000000000) pt93.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-12389623/12500000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4949435091/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1418594701/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-663389603/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1356914187/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3351399103/5000000000) := imul_px (-1356914187/2000000000) (-3351399103/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-242757497/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-898398819/10000000000) := imul_px (-242757497/2500000000) (-898398819/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (643085813/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1648600897/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-242757497/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-898398819/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp224 rp225 h1 h2
  have hx3r : (193905068949756917/12800000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31054473563806594733/2048000000000000000) := imul_nn (193905068949756917/12800000000000000) (31054473563806594733/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2707907/1048576) (2723389/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (663/256) (7741/1048576) (by norm_num) hx3
  have hc3r : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1059645249/1250000000) := cos_encl2 _ (663/256) (isub (-534674233/625000000) (-1059645249/1250000000) (imul_py (-2129022723/2500000000) (-2128964707/2500000000) pt96.1 hd3.1 (by norm_num)) (imul_px (-9674209/2500000000) (9674209/2500000000) pt96.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (21218573/40000000) := sin_encl2 _ (663/256) (iadd (5178762153/10000000000) (21218573/40000000) (imul_nn (2620815641/5000000000) (5241774121/10000000000) pt96.2 hd3.1 (by norm_num)) (imul_nx (-62869129/10000000000) (62869129/10000000000) pt96.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-534674233/625000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1059645249/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5178762153/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (21218573/40000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4691197137/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-913902089/2000000000) := imul_px (-4691197137/10000000000) (-913902089/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2791548371/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1454456149/5000000000) := imul_nn (2791548371/10000000000) (1454456149/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-184471009/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1272308651/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1820518383/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (2010513479/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp226 rp227 h1 h2
  have hx4r : (244680954737496087/12800000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1959319135290054413/102400000000000000) := imul_nn (244680954737496087/12800000000000000) (1959319135290054413/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (279069/1048576) (298467/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (141/512) (9699/1048576) (by norm_num) hx4
  have hc4r : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9648342527/10000000000) := cos_encl2 _ (141/512) (isub (9597626831/10000000000) (9648342527/10000000000) (imul_nn (4811389423/5000000000) (601449407/625000000) pt99.1 hd4.1 (by norm_num)) (imul_px (-5030403/2000000000) (5030403/2000000000) pt99.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2808240139/10000000000) := sin_encl2 _ (141/512) (iadd (2630100807/10000000000) (2808240139/10000000000) (imul_nn (271911231/1000000000) (679807159/2500000000) pt99.2 hd4.1 (by norm_num)) (imul_px (-89011503/10000000000) (89011503/10000000000) pt99.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9597626831/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9648342527/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2630100807/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2808240139/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4400529901/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (904130817/2000000000) := imul_nn (4400529901/10000000000) (904130817/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (150738269/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (657889281/5000000000) := imul_nn (150738269/1250000000) (657889281/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2924761829/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1624172717/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (605284907/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3326292041/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp228 rp229 h1 h2
  have hx5r : (568131583088907951/25600000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4549398147079986233/204800000000000000) := imul_nn (568131583088907951/25600000000000000) (4549398147079986233/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3505101/1048576) (3527731/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1717/512) (11315/1048576) (by norm_num) hx5
  have hc5r : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-975301581/1000000000) := cos_encl2 _ (1717/512) (isub (-979897989/1000000000) (-975301581/1000000000) (imul_py (-9776282443/10000000000) (-9775713257/10000000000) pt102.1 hd5.1 (by norm_num)) (imul_nx (-22697447/10000000000) (22697447/10000000000) pt102.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-499446443/2500000000) := sin_encl2 _ (1717/512) (iadd (-110444827/500000000) (-499446443/2500000000) (imul_py (-525850597/2500000000) (-525819981/2500000000) pt102.2 hd5.1 (by norm_num)) (imul_nx (-13186769/1250000000) (13186769/1250000000) pt102.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-979897989/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-975301581/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-110444827/500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-499446443/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-812758993/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3944283439/10000000000) := imul_px (-812758993/2000000000) (-3944283439/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-916065013/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-50496133/625000000) := imul_px (-916065013/10000000000) (-50496133/625000000) hp5 hs5 (by norm_num)
  have hS5 : (-71189571/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-139187601/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1055179761/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2518353913/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp230 rp231 h1 h2
  have hx6r : (632491092637173713/25600000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10129532983338917663/409600000000000000) := imul_nn (632491092637173713/25600000000000000) (10129532983338917663/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6141641/1048576) (6166839/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (3005/512) (12599/1048576) (by norm_num) hx6
  have hc6r : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9203350363/10000000000) := cos_encl2 _ (3005/512) (isub (284562823/312500000) (9203350363/10000000000) (imul_nn (366173997/400000000) (4577505387/5000000000) pt105.1 hd6.1 (by norm_num)) (imul_nx (-48339589/10000000000) (48339589/10000000000) pt105.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-782572839/2000000000) := sin_encl2 _ (3005/512) (iadd (-4133155789/10000000000) (-782572839/2000000000) (imul_py (-4023155197/10000000000) (-4022864787/10000000000) pt105.2 hd6.1 (by norm_num)) (imul_px (-6875037/625000000) (6875037/625000000) pt105.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (284562823/312500000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9203350363/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-4133155789/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-782572839/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1661834989/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3454575189/10000000000) := imul_nn (1661834989/5000000000) (3454575189/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1551423871/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-714092603/5000000000) := imul_px (-1551423871/10000000000) (-714092603/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1092318421/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (21551853/78125000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (558935651/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (1090168707/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp232 rp233 h1 h2
  have hx7r : (686906282616195787/25600000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13751260545842929617/512000000000000000) := imul_nn (686906282616195787/25600000000000000) (13751260545842929617/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1782089/1048576) (1809079/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3507/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-160475667/1250000000) := cos_encl2 _ (3507/2048) (isub (-307748507/2000000000) (-160475667/1250000000) (imul_py (-1411332377/10000000000) (-705607747/5000000000) pt108.1 hd7.1 (by norm_num)) (imul_px (-63705079/5000000000) (63705079/5000000000) pt108.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4959034861/5000000000) := sin_encl2 _ (3507/2048) (iadd (9880922617/10000000000) (4959034861/5000000000) (imul_nn (1237385779/1250000000) (9899906107/10000000000) pt108.2 hd7.1 (by norm_num)) (imul_nx (-3632723/2000000000) (3632723/2000000000) pt108.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-307748507/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-160475667/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9880922617/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4959034861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-530888323/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-6713537/156250000) := imul_px (-530888323/10000000000) (-6713537/156250000) hp7 hc7 (by norm_num)
  have hi7 : (826741411/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3421876809/10000000000) := imul_nn (826741411/2500000000) (3421876809/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1653748519/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (36390169/156250000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (773180259/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1128011379/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp234 rp235 h1 h2
  have hx8r : (734042864212652053/25600000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58779574058689110109/2048000000000000000) := imul_nn (734042864212652053/25600000000000000) (58779574058689110109/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3712803/1048576) (3741917/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (455/128) (14557/1048576) (by norm_num) hx8
  have hc8r : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9102214141/10000000000) := cos_encl2 _ (455/128) (isub (-230363981/250000000) (-9102214141/10000000000) (imul_py (-9158827981/10000000000) (-45789727/50000000) pt111.1 hd8.1 (by norm_num)) (imul_nx (-55731259/10000000000) (55731259/10000000000) pt111.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3886922091/10000000000) := sin_encl2 _ (455/128) (iadd (-4141606311/10000000000) (-3886922091/10000000000) (imul_py (-2007228813/5000000000) (-501758847/1250000000) pt111.2 hd8.1 (by norm_num)) (imul_nx (-25429737/2000000000) (25429737/2000000000) pt111.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-230363981/250000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-9102214141/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4141606311/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-3886922091/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2955271627/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2825912747/10000000000) := imul_px (-2955271627/10000000000) (-2825912747/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-332071543/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1206750633/10000000000) := imul_px (-332071543/2500000000) (-1206750633/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-325380777/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-496941931/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2537615123/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (3305294883/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp236 rp237 h1 h2
  have hx9r : (193905068949838813/6400000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62108947127588116637/2048000000000000000) := imul_nn (193905068949838813/6400000000000000) (62108947127588116637/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2707685/524288) (2723099/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (10607/2048) (7707/524288) (by norm_num) hx9
  have hc9r : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (578959077/1250000000) := cos_encl2 _ (10607/2048) (isub (4368643061/10000000000) (578959077/1250000000) (imul_nn (4499914717/10000000000) (14063753/31250000) pt114.1 hd9.1 (by norm_num)) (imul_nx (-16408957/1250000000) (16408957/1250000000) pt114.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2215740761/2500000000) := sin_encl2 _ (10607/2048) (iadd (-89962391/100000000) (-2215740761/2500000000) (imul_py (-4465041747/5000000000) (-178582373/200000000) pt114.2 hd9.1 (by norm_num)) (imul_px (-33077803/5000000000) (33077803/5000000000) pt114.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4368643061/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (578959077/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-89962391/100000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-2215740761/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1269360249/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (696396707/5000000000) := imul_nn (1269360249/10000000000) (696396707/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2705265161/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-643809349/2500000000) := imul_px (-2705265161/10000000000) (-643809349/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (-32162859/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (895851483/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-83825019/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (730057487/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp238 rp239 h1 h2
  have hx10r : (81281253782656783/2560000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32543586411843956223/1024000000000000000) := imul_nn (81281253782656783/2560000000000000) (32543586411843956223/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (350531/1048576) (382653/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (179/512) (16061/1048576) (by norm_num) hx10
  have hc10r : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472376559/500000000) := cos_encl2 _ (179/512) (isub (9341498447/10000000000) (472376559/500000000) (imul_nn (939396377/1000000000) (9395065857/10000000000) pt117.1 hd10.1 (by norm_num)) (imul_px (-52465323/10000000000) (52465323/10000000000) pt117.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (3569212267/10000000000) := sin_encl2 _ (179/512) (iadd (656200541/2000000000) (3569212267/10000000000) (imul_nn (3424906583/10000000000) (3425308389/10000000000) pt117.2 hd10.1 (by norm_num)) (imul_px (-71951939/5000000000) (71951939/5000000000) pt117.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9341498447/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (472376559/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (656200541/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (3569212267/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2558092733/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2681905981/10000000000) := imul_nn (2558092733/10000000000) (2681905981/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (5615473/62500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (126650703/1250000000) := imul_nn (5615473/62500000) (126650703/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (1262964937/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (447219683/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (365412821/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1743263111/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp240 rp241 h1 h2
  have hx11r : (423228515648747101/12800000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67781305676216767221/2048000000000000000) := imul_nn (423228515648747101/12800000000000000) (67781305676216767221/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1728767/1048576) (1762049/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3409/2048) (16641/1048576) (by norm_num) hx11
  have hc11r : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-194512449/2500000000) := cos_encl2 _ (3409/2048) (isub (-547087817/5000000000) (-194512449/2500000000) (imul_py (-468085831/5000000000) (-117006721/1250000000) pt120.1 hd11.1 (by norm_num)) (imul_px (-39500993/2500000000) (39500993/2500000000) pt120.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2492734957/2500000000) := sin_encl2 _ (3409/2048) (iadd (621248237/625000000) (2492734957/2500000000) (imul_nn (398193157/400000000) (1991216539/2000000000) pt120.2 hd11.1 (by norm_num)) (imul_nx (-14857133/10000000000) (14857133/10000000000) pt120.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-547087817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-194512449/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (621248237/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2492734957/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-147416339/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-3155323/156250000) := imul_px (-147416339/5000000000) (-3155323/156250000) hp11 hc11 (by norm_num)
  have hi11 : (128994609/500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (671683503/2500000000) := imul_nn (128994609/500000000) (671683503/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (557774299/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (421977099/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1655358911/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4429997123/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp242 rp243 h1 h2
  have hx12r : (877172047374833239/25600000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70240856269582638431/2048000000000000000) := imul_nn (877172047374833239/25600000000000000) (70240856269582638431/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (2986469/1048576) (3021339/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (5867/2048) (17435/1048576) (by norm_num) hx12
  have hc12r : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-299138913/312500000) := cos_encl2 _ (5867/2048) (isub (-9664667671/10000000000) (-299138913/312500000) (imul_py (-1923844259/2000000000) (-1202236449/1250000000) pt123.1 hd12.1 (by norm_num)) (imul_px (-5680797/1250000000) (5680797/1250000000) pt123.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2893178279/10000000000) := sin_encl2 _ (5867/2048) (iadd (257291687/1000000000) (2893178279/10000000000) (imul_nn (2732858661/10000000000) (341654561/1250000000) pt123.2 hd12.1 (by norm_num)) (imul_nx (-159941791/10000000000) (159941791/10000000000) pt123.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9664667671/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-299138913/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (257291687/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (2893178279/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-77599677/312500000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-7393213/31250000) := imul_px (-77599677/312500000) (-7393213/31250000) hp12 hc12 (by norm_num)
  have hi12 : (317947977/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (148671649/2000000000) := imul_nn (317947977/5000000000) (148671649/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-63023117/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (126248579/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (246663361/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (646669421/1250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp244 rp245 h1 h2
  have hx13r : (905427123183591447/25600000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7250342348739050881/204800000000000000) := imul_nn (905427123183591447/25600000000000000) (7250342348739050881/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (259019/65536) (261237/65536) hx13r (by norm_num)
  have hd13 := dtrig _ (8129/2048) (1109/65536) (by norm_num) hx13
  have hc13r : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-265621611/400000000) := cos_encl2 _ (8129/2048) (isub (-3445358019/5000000000) (-265621611/400000000) (imul_py (-6766112533/10000000000) (-338257189/500000000) pt126.1 hd13.1 (by norm_num)) (imul_nx (-24920701/2000000000) (24920701/2000000000) pt126.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7247853777/10000000000) := sin_encl2 _ (8129/2048) (iadd (-7477900323/10000000000) (-7247853777/10000000000) (imul_py (-3681702093/5000000000) (-3681174957/5000000000) pt126.2 hd13.1 (by norm_num)) (imul_nx (-114496137/10000000000) (114496137/10000000000) pt126.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3445358019/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-265621611/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7477900323/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-7247853777/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1694637603/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-313790679/2000000000) := imul_px (-1694637603/10000000000) (-313790679/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-919522079/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1712442711/10000000000) := imul_px (-919522079/5000000000) (-1712442711/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1946730071/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-558964763/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1053784809/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3460912657/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp246 rp247 h1 h2
  have hx14r : (11644840466923187/320000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9324779192032471073/256000000000000000) := imul_nn (11644840466923187/320000000000000) (9324779192032471073/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5215823/1048576) (5252529/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10223/2048) (18353/1048576) (by norm_num) hx14
  have hc14r : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2925171627/10000000000) := cos_encl2 _ (10223/2048) (isub (2588259759/10000000000) (2925171627/10000000000) (imul_nn (689126137/2500000000) (1378463419/5000000000) pt129.1 hd14.1 (by norm_num)) (imul_nx (-168244789/10000000000) (168244789/10000000000) pt129.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9562732017/10000000000) := sin_encl2 _ (10223/2048) (iadd (-9660712189/10000000000) (-9562732017/10000000000) (imul_py (-2403114573/2500000000) (-4805492957/5000000000) pt129.2 hd14.1 (by norm_num)) (imul_px (-48253897/10000000000) (48253897/10000000000) pt129.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2588259759/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2925171627/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9660712189/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9562732017/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (586557491/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (690816669/10000000000) := imul_nn (586557491/10000000000) (690816669/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-285187583/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-433425747/2000000000) := imul_px (-285187583/1250000000) (-433425747/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-68008629/500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (65925953/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-86965523/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (646891961/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp248 rp249 h1 h2
  have hx15r : (955941720988748663/25600000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299017402478833753/8000000000000000) := imul_nn (955941720988748663/25600000000000000) (299017402478833753/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3106649/524288) (3125415/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (3043/512) (9383/524288) (by norm_num) hx15
  have hc15r : (9366963481/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9487780663/10000000000) := cos_encl2 _ (3043/512) (isub (9366963481/10000000000) (9487780663/10000000000) (imul_nn (9426617137/10000000000) (9428127007/10000000000) pt132.1 hd15.1 (by norm_num)) (imul_nx (-7456707/1250000000) (7456707/1250000000) pt132.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-14007847/40000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1581982063/5000000000) := sin_encl2 _ (3043/512) (iadd (-14007847/40000000) (-1581982063/5000000000) (imul_py (-3333229839/10000000000) (-3332696037/10000000000) pt132.2 hd15.1 (by norm_num)) (imul_px (-168731911/10000000000) (168731911/10000000000) pt132.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9366963481/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9487780663/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-14007847/40000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1581982063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (255245003/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2157694983/10000000000) := imul_nn (255245003/1250000000) (2157694983/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-796410201/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-344865669/5000000000) := imul_px (-796410201/10000000000) (-344865669/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (170446861/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2289546889/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-970341247/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (75506573/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp250 rp251 h1 h2
  have hx16r : (489361909475155613/12800000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19593191352894297123/512000000000000000) := imul_nn (489361909475155613/12800000000000000) (19593191352894297123/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (558139/1048576) (596933/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (141/256) (19397/1048576) (by norm_num) hx16
  have hc16r : (842288913/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4308985593/5000000000) := cos_encl2 _ (141/256) (isub (842288913/1000000000) (4308985593/5000000000) (imul_nn (851970119/1000000000) (4260579563/5000000000) pt135.1 hd16.1 (by norm_num)) (imul_px (-4840603/500000000) (4840603/500000000) pt135.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2537503809/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5391159029/10000000000) := sin_encl2 _ (141/256) (iadd (2537503809/5000000000) (5391159029/10000000000) (imul_nn (1046527121/2000000000) (2616765521/5000000000) pt135.2 hd16.1 (by norm_num)) (imul_px (-157627987/10000000000) (157627987/10000000000) pt135.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (842288913/1000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4308985593/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2537503809/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5391159029/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (354138643/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (47297937/250000000) := imul_nn (354138643/2000000000) (47297937/250000000) hp16 hc16 (by norm_num)
  have hi16 : (1066888263/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (591765033/5000000000) := imul_nn (1066888263/10000000000) (591765033/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2452480659/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4181464369/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (12068377/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (35751653/200000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp252 rp253 h1 h2
  have hx17r : (250031077612878107/6400000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80086441596462356637/2048000000000000000) := imul_nn (250031077612878107/6400000000000000) (80086441596462356637/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1434277/1048576) (1473883/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (355/256) (19803/1048576) (by norm_num) hx17
  have hc17r : (1644405803/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2016063219/10000000000) := cos_encl2 _ (355/256) (isub (1644405803/10000000000) (2016063219/10000000000) (imul_nn (18300713/100000000) (915198861/5000000000) pt138.1 hd17.1 (by norm_num)) (imul_px (-185665497/10000000000) (185665497/10000000000) pt138.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4897366851/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9865623273/10000000000) := sin_encl2 _ (355/256) (iadd (4897366851/5000000000) (9865623273/10000000000) (imul_nn (1965860377/2000000000) (983105509/1000000000) pt138.2 hd17.1 (by norm_num)) (imul_px (-34568183/10000000000) (34568183/10000000000) pt138.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1644405803/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (2016063219/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4897366851/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9865623273/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (20881477/625000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (42815671/1000000000) := imul_nn (20881477/625000000) (42815671/1000000000) hp17 hc17 (by norm_num)
  have hi17 : (995026929/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (261898583/1250000000) := imul_nn (995026929/5000000000) (261898583/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (2786584291/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4609621079/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1043300437/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1941385657/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp254 rp255 h1 h2
  have hx18r : (127537653817126759/3200000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4085106924023809751/102400000000000000) := imul_nn (127537653817126759/3200000000000000) (4085106924023809751/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (35325/16384) (35955/16384) hx18r (by norm_num)
  have hd18 := dtrig _ (4455/2048) (315/16384) (by norm_num) hx18
  have hc18r : (-5841669799/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5524239597/10000000000) := cos_encl2 _ (4455/2048) (isub (-5841669799/10000000000) (-5524239597/10000000000) (imul_py (-710434989/1250000000) (-1420607371/2500000000) pt141.1 hd18.1 (by norm_num)) (imul_px (-158189887/10000000000) (158189887/10000000000) pt141.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (162341823/200000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8337153851/10000000000) := sin_encl2 _ (4455/2048) (iadd (162341823/200000000) (8337153851/10000000000) (imul_nn (8226362157/10000000000) (2056970711/2500000000) pt141.2 hd18.1 (by norm_num)) (imul_nx (-109271007/10000000000) (109271007/10000000000) pt141.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-5841669799/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-5524239597/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (162341823/200000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (8337153851/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1202431157/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1086879571/10000000000) := imul_px (-1202431157/10000000000) (-1086879571/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (63880651/400000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (858046919/5000000000) := imul_nn (63880651/400000000) (858046919/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (792076567/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (880685377/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3683617149/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (21870567/39062500) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-798121123/5000000000) (-173266749/2500000000) hM hS18 (by norm_num)
  have e2 := imul_nn (50793627093/10000000000) (38638457337/5000000000) hT hI18 (by norm_num)
  have e3 := icmul (-10821880413/5000000000) (-9781916139/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (27553624021/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (285100077/50000000) := iadd (27553624021/10000000000) (285100077/50000000) (iadd (49197384847/10000000000) (38291923839/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (10921993287/5000000000) (48621745219/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-634246443/2500000000) (-805791251/5000000000) hM hI18 (by norm_num)
  have f3 := icmul (574925859/200000000) (7722422271/2500000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-929265001/1250000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (22412438041/10000000000) := isub (-929265001/1250000000) (22412438041/10000000000) (isub (5863892269/2500000000) (51158730991/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (118877453/2500000000) (544851619/10000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (22021357229/10000000000) (23685949473/10000000000) hT hi18 (by norm_num)
  have hY := iadd (22496867041/10000000000) (6057700273/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-829812537/500000000) (-7493525167/5000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-777605021/10000000000) (-34934731/500000000) hM hi18 (by norm_num)
  have hYI := isub (-397438903/250000000) (-14209445313/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-38151376009/200000000) (-951887512207/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12927246093/10000000000) (8626403809/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (206917418181/10000000000) (229372015979/10000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (12903139/62500000) (592148737/2000000000) hwi hi18 (by norm_num)
  have hZ := iadd (208981920421/10000000000) (14520797479/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2074531343/10000000000) (-21953687/156250000) hwi hr18 (by norm_num)
  have g4 := imul_py (-163678353201/5000000000) (-1187640507/39062500) hw hi18 (by norm_num)
  have hZI := isub (301961438449/10000000000) (162975835217/5000000000) g3 g4 (by norm_num)
  have hPR2 : (3281146473/2000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (46847196509/10000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (106857227/1000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (31870251613/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3281146473/2000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (106857227/1000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (35/64) (9/16) (28267/2048) (1726685/8388608) (3281146473/2000000000) (106857227/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (28267/2048) ≤ t) (h4 : t ≤ (14147/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28267/2048) ≤ t ∧ t ≤ (14147/1024) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp222 rp223 h1 h2
  have hx2r : (9796595676430824369/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4902976581697059299/512000000000000000) := imul_nn (9796595676430824369/1024000000000000000) (4902976581697059299/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3443315/1048576) (3453325/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6735/2048) (5005/1048576) (by norm_num) hx2
  have hc2r : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9885073331/10000000000) := cos_encl2 _ (6735/2048) (isub (-395966673/400000000) (-9885073331/10000000000) (imul_py (-4946088211/5000000000) (-4946031867/5000000000) pt147.1 hd2.1 (by norm_num)) (imul_nx (-6990403/10000000000) (6990403/10000000000) pt147.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-354323931/2500000000) := sin_encl2 _ (6735/2048) (iadd (-302349179/2000000000) (-354323931/2500000000) (imul_py (-5720817/39062500) (-1464512467/10000000000) pt147.2 hd2.1 (by norm_num)) (imul_nx (-47216743/10000000000) (47216743/10000000000) pt147.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-395966673/400000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9885073331/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-302349179/2000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-354323931/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1355198611/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6693455977/10000000000) := imul_px (-1355198611/2000000000) (-6693455977/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-517396053/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-959690051/10000000000) := imul_px (-517396053/5000000000) (-959690051/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (644801389/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3306544023/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-517396053/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-959690051/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp224 rp225 h1 h2
  have hx3r : (15527236781877560263/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15542068047800328853/1024000000000000000) := imul_nn (15527236781877560263/1024000000000000000) (15542068047800328853/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1361353/524288) (1369143/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5333/2048) (3895/524288) (by norm_num) hx3
  have hc3r : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8551179911/10000000000) := cos_encl2 _ (5333/2048) (isub (-345100041/400000000) (-8551179911/10000000000) (imul_py (-4294729493/5000000000) (-171784439/200000000) pt150.1 hd3.1 (by norm_num)) (imul_px (-38042039/10000000000) (38042039/10000000000) pt150.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2592237807/5000000000) := sin_encl2 _ (5333/2048) (iadd (5056710009/10000000000) (2592237807/5000000000) (imul_nn (1280130539/2500000000) (5120663467/10000000000) pt150.2 hd3.1 (by norm_num)) (imul_nx (-63812147/10000000000) (63812147/10000000000) pt150.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-345100041/400000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8551179911/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (5056710009/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2592237807/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4731070997/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4609408899/10000000000) := imul_px (-4731070997/10000000000) (-4609408899/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (340719707/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (177688491/625000000) := imul_nn (340719707/1250000000) (177688491/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-376766013/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-325716219/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (33819311/200000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (376665161/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp226 rp227 h1 h2
  have hx4r : (19593191352874792893/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (980595316338783733/51200000000000000) := imul_nn (19593191352874792893/1024000000000000000) (980595316338783733/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (298019/1048576) (317405/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (601/2048) (9693/1048576) (by norm_num) hx4
  have hc4r : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799617723/5000000000) := cos_encl2 _ (601/2048) (isub (9545347677/10000000000) (4799617723/5000000000) (imul_nn (4786043533/5000000000) (9572496057/10000000000) pt153.1 hd4.1 (by norm_num)) (imul_px (-26739389/10000000000) (26739389/10000000000) pt153.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2981119709/10000000000) := sin_encl2 _ (601/2048) (iadd (2804020479/10000000000) (2981119709/10000000000) (imul_nn (2892508299/10000000000) (2892631889/10000000000) pt153.2 hd4.1 (by norm_num)) (imul_px (-4424391/500000000) (4424391/500000000) pt153.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9545347677/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4799617723/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (2804020479/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (2981119709/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4376559811/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4497645353/10000000000) := imul_nn (4376559811/10000000000) (4497645353/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (160706081/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1396779909/10000000000) := imul_nn (160706081/1250000000) (1396779909/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2869495759/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3194780477/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1488307099/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1640052857/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp228 rp229 h1 h2
  have hx5r : (45493981470748331589/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2276871814721780353/102400000000000000) := imul_nn (45493981470748331589/2048000000000000000) (2276871814721780353/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (881931/262144) (887541/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (27/8) (2805/262144) (by norm_num) hx5
  have hc5r : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9703533547/10000000000) := cos_encl2 _ (27/8) (isub (-9753588421/10000000000) (-9703533547/10000000000) (imul_py (-486441973/500000000) (-2432070627/2500000000) pt156.1 hd5.1 (by norm_num)) (imul_nx (-24748961/10000000000) (24748961/10000000000) pt156.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1104352467/5000000000) := sin_encl2 _ (27/8) (iadd (-483407781/2000000000) (-1104352467/5000000000) (imul_py (-3700701/16000000) (-1156402857/5000000000) pt156.2 hd5.1 (by norm_num)) (imul_nx (-5205039/500000000) (5205039/500000000) pt156.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9753588421/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9703533547/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-483407781/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1104352467/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4044970391/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3924271981/10000000000) := imul_px (-4044970391/10000000000) (-3924271981/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-62649063/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-44661869/500000000) := imul_px (-62649063/625000000) (-44661869/500000000) hp5 hs5 (by norm_num)
  have hS5 : (-146934329/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-45593219/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (197422919/1000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1193434167/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp230 rp231 h1 h2
  have hx6r : (50647664916643029307/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5069604242236376983/204800000000000000) := imul_nn (50647664916643029307/2048000000000000000) (5069604242236376983/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3083205/524288) (3095611/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (3017/512) (6203/524288) (by norm_num) hx6
  have hc6r : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9291828063/10000000000) := cos_encl2 _ (3017/512) (isub (9201085673/10000000000) (9291828063/10000000000) (imul_nn (4623066639/5000000000) (4623390229/5000000000) pt159.1 hd6.1 (by norm_num)) (imul_nx (-9009521/2000000000) (9009521/2000000000) pt159.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-739566313/2000000000) := sin_encl2 _ (3017/512) (iadd (-489612577/1250000000) (-739566313/2000000000) (imul_py (-1903749667/5000000000) (-3807232847/10000000000) pt159.2 hd6.1 (by norm_num)) (imul_px (-54700641/5000000000) (54700641/5000000000) pt159.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9201085673/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9291828063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-489612577/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-739566313/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3358372227/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3487786233/10000000000) := imul_nn (3358372227/10000000000) (3487786233/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-735125099/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-674849429/5000000000) := imul_px (-735125099/5000000000) (-674849429/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (436579519/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2758294729/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (31498687/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (259292369/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp232 rp233 h1 h2
  have hx7r : (55005042183320131193/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6882197719674529497/256000000000000000) := imul_nn (55005042183320131193/2048000000000000000) (6882197719674529497/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1808517/1048576) (1835899/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3559/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-766661213/5000000000) := cos_encl2 _ (3559/2048) (isub (-895483209/5000000000) (-766661213/5000000000) (imul_py (-831107633/5000000000) (-831036789/5000000000) pt162.1 hd7.1 (by norm_num)) (imul_px (-8046947/625000000) (8046947/625000000) pt162.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9882587501/10000000000) := sin_encl2 _ (3559/2048) (iadd (9838340687/10000000000) (9882587501/10000000000) (imul_nn (394401753/400000000) (9860884363/10000000000) pt162.2 hd7.1 (by norm_num)) (imul_nx (-10851569/5000000000) (10851569/5000000000) pt162.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-895483209/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-766661213/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9838340687/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9882587501/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-617909193/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-256587607/5000000000) := imul_px (-617909193/10000000000) (-256587607/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (823178561/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (852408733/2500000000) := imul_nn (823178561/2500000000) (852408733/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (782494201/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (449023903/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (949173309/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (555850551/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp234 rp235 h1 h2
  have hx8r : (58779574058637494567/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29417859490157244869/1024000000000000000) := imul_nn (58779574058637494567/2048000000000000000) (29417859490157244869/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3741549/1048576) (3770515/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (917/256) (14483/1048576) (by norm_num) hx8
  have hc8r : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2246474733/2500000000) := cos_encl2 _ (917/256) (isub (-9104533447/10000000000) (-2246474733/2500000000) (imul_py (-9045647607/10000000000) (-2261196193/2500000000) pt165.1 hd8.1 (by norm_num)) (imul_nx (-736073/125000000) (736073/125000000) pt165.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4138016707/10000000000) := sin_encl2 _ (917/256) (iadd (-1097075381/2500000000) (-4138016707/10000000000) (imul_py (-85267249/200000000) (-4262955781/10000000000) pt165.2 hd8.1 (by norm_num)) (imul_nx (-62469537/5000000000) (62469537/5000000000) pt165.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-9104533447/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2246474733/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1097075381/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4138016707/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-583996883/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-43590641/156250000) := imul_px (-583996883/2000000000) (-43590641/156250000) hp8 hc8 (by norm_num)
  have hi8 : (-1407405677/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1284706553/10000000000) := imul_px (-1407405677/10000000000) (-1284706553/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1354996013/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-544681509/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2389287559/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (632419571/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp236 rp237 h1 h2
  have hx9r : (15527236781884118207/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31084136095588109317/1024000000000000000) := imul_nn (15527236781884118207/512000000000000000) (31084136095588109317/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1361547/262144) (1369205/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10667/2048) (3829/262144) (by norm_num) hx9
  have hc9r : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1222127843/2500000000) := cos_encl2 _ (10667/2048) (isub (578886569/1250000000) (1222127843/2500000000) (imul_nn (4759548073/10000000000) (4760055851/10000000000) pt168.1 hd9.1 (by norm_num)) (imul_nx (-128455521/10000000000) (128455521/10000000000) pt168.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-545247299/625000000) := sin_encl2 _ (10667/2048) (iadd (-8863950209/10000000000) (-545247299/625000000) (imul_py (-1099302821/1250000000) (-351739377/400000000) pt168.2 hd9.1 (by norm_num)) (imul_px (-69527641/10000000000) (69527641/10000000000) pt168.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (578886569/1250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1222127843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8863950209/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-545247299/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1345618013/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (147002757/1000000000) := imul_nn (1345618013/10000000000) (147002757/1000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1332742239/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-158427969/625000000) := imul_px (-1332742239/5000000000) (-158427969/625000000) hp9 hs9 (by norm_num)
  have hS9 : (-4689/5000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (925346061/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-276196919/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (627250351/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp238 rp239 h1 h2
  have hx10r : (6508717282363624037/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16287335655299693943/512000000000000000) := imul_nn (6508717282363624037/204800000000000000) (16287335655299693943/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (95547/262144) (103621/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (389/1024) (4037/262144) (by norm_num) hx10
  have hc10r : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9344185709/10000000000) := cos_encl2 _ (389/1024) (isub (9228874967/10000000000) (9344185709/10000000000) (imul_nn (9285979711/10000000000) (1857416193/2000000000) pt171.1 hd10.1 (by norm_num)) (imul_px (-7138093/1250000000) (7138093/1250000000) pt171.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1925568407/5000000000) := sin_encl2 _ (389/1024) (iadd (178232813/500000000) (1925568407/5000000000) (imul_nn (926919171/2500000000) (370811639/1000000000) pt171.2 hd10.1 (by norm_num)) (imul_px (-17877553/1250000000) (17877553/1250000000) pt171.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9228874967/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9344185709/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (178232813/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1925568407/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2527251717/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (663142229/2500000000) := imul_nn (2527251717/10000000000) (663142229/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (24403797/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1093236599/10000000000) := imul_nn (24403797/250000000) (1093236599/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2517873717/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3577914977/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (699954961/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (34409739/200000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp240 rp241 h1 h2
  have hx11r : (33890652838082533439/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (33923024424291173661/1024000000000000000) := imul_nn (33890652838082533439/1024000000000000000) (33923024424291173661/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (881019/524288) (897669/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (1737/1024) (8325/524288) (by norm_num) hx11
  have hc11r : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1093940211/10000000000) := cos_encl2 _ (1737/1024) (isub (-352293547/2500000000) (-1093940211/10000000000) (imul_py (-250327219/2000000000) (-39108697/312500000) pt174.1 hd11.1 (by norm_num)) (imul_px (-157538093/10000000000) (157538093/10000000000) pt174.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9941235477/10000000000) := sin_encl2 _ (1737/1024) (iadd (396009443/400000000) (9941235477/10000000000) (imul_nn (9920110401/10000000000) (9921361151/10000000000) pt174.2 hd11.1 (by norm_num)) (imul_nx (-9937163/5000000000) (9937163/5000000000) pt174.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-352293547/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1093940211/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (396009443/400000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9941235477/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-379711069/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-56785831/2000000000) := imul_px (-379711069/10000000000) (-56785831/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (513915777/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2678729983/10000000000) := imul_nn (513915777/2000000000) (2678729983/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (267270331/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1646992911/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1634766923/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4399216933/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp242 rp243 h1 h2
  have hx12r : (70240856269530909821/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35153974374563469271/1024000000000000000) := imul_nn (70240856269530909821/2048000000000000000) (35153974374563469271/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (188833/65536) (191007/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (5935/2048) (1087/65536) (by norm_num) hx12
  have hc12r : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9663307047/10000000000) := cos_encl2 _ (5935/2048) (isub (-2436166891/2500000000) (-9663307047/10000000000) (imul_py (-9704654757/10000000000) (-4851659927/5000000000) pt177.1 hd12.1 (by norm_num)) (imul_px (-40012807/10000000000) (40012807/10000000000) pt177.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (643341207/2500000000) := sin_encl2 _ (5935/2048) (iadd (225110429/1000000000) (643341207/2500000000) (imul_nn (1206034321/5000000000) (603100119/2500000000) pt177.2 hd12.1 (by norm_num)) (imul_nx (-628767/39062500) (628767/39062500) pt177.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-2436166891/2500000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9663307047/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (225110429/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (643341207/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2503744423/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1194142323/5000000000) := imul_px (-2503744423/10000000000) (-1194142323/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (556360031/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (330593517/5000000000) := imul_nn (556360031/10000000000) (330593517/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-14623271/400000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (113212647/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3825893877/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (5060403967/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp244 rp245 h1 h2
  have hx13r : (72503423487338751933/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3628633856002099721/102400000000000000) := imul_nn (72503423487338751933/2048000000000000000) (3628633856002099721/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4179521/1048576) (4215231/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (4099/1024) (17855/1048576) (by norm_num) hx13
  have hc13r : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399006193/625000000) := cos_encl2 _ (4099/1024) (isub (-3321714499/5000000000) (-399006193/625000000) (imul_py (-6514236241/10000000000) (-1302658369/2000000000) pt180.1 hd13.1 (by norm_num)) (imul_nx (-129192757/10000000000) (129192757/10000000000) pt180.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3737559377/5000000000) := sin_encl2 _ (4099/1024) (iadd (-7698065633/10000000000) (-3737559377/5000000000) (imul_py (-7587142163/10000000000) (-474127639/625000000) pt180.2 hd13.1 (by norm_num)) (imul_nx (-11092347/1000000000) (11092347/1000000000) pt180.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3321714499/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-399006193/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7698065633/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3737559377/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-408455541/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-377091077/2500000000) := imul_px (-408455541/2500000000) (-377091077/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-378637907/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-883069183/5000000000) := imul_px (-378637907/2000000000) (-883069183/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1999403939/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-150665783/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (966352171/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3294265601/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp246 rp247 h1 h2
  have hx14r : (932477919202599793/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4666843005259962793/128000000000000000) := imul_nn (932477919202599793/25600000000000000) (4666843005259962793/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5252257/1048576) (5288799/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5147/1024) (18271/1048576) (by norm_num) hx14
  have hc14r : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (325417531/1000000000) := cos_encl2 _ (5147/1024) (isub (2922251691/10000000000) (325417531/1000000000) (imul_nn (1543989537/5000000000) (3088447927/10000000000) pt183.1 hd14.1 (by norm_num)) (imul_nx (-165727383/10000000000) (165727383/10000000000) pt183.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4727932861/5000000000) := sin_encl2 _ (5147/1024) (iadd (-9564939427/10000000000) (-4727932861/5000000000) (imul_py (-2377781127/2500000000) (-9509680641/10000000000) pt183.2 hd14.1 (by norm_num)) (imul_px (-53814919/10000000000) (53814919/10000000000) pt183.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2922251691/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (325417531/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9564939427/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-4727932861/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (26489901/400000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (384257547/5000000000) := imul_nn (26489901/400000000) (384257547/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2258882703/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-428582089/2000000000) := imul_px (-2258882703/10000000000) (-428582089/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-668578207/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (82925981/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-326178361/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (287838789/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp248 rp249 h1 h2
  have hx15r : (76548455034529627357/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (149651508574240673/4000000000000000) := imul_nn (76548455034529627357/2048000000000000000) (149651508574240673/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3125307/524288) (3144133/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12245/2048) (9413/524288) (by norm_num) hx15
  have hc15r : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9594698577/10000000000) := cos_encl2 _ (12245/2048) (isub (9485612757/10000000000) (9594698577/10000000000) (imul_nn (9539386807/10000000000) (9540924527/10000000000) pt186.1 hd15.1 (by norm_num)) (imul_nx (-1075481/200000000) (1075481/200000000) pt186.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-705835823/2500000000) := sin_encl2 _ (12245/2048) (iadd (-316641911/1000000000) (-705835823/2500000000) (imul_py (-599024513/2000000000) (-2994639837/10000000000) pt186.2 hd15.1 (by norm_num)) (imul_px (-34259309/2000000000) (34259309/2000000000) pt186.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9485612757/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9594698577/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-316641911/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-705835823/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (516956271/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2182010073/10000000000) := imul_nn (516956271/2500000000) (2182010073/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-720101663/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-615477379/10000000000) := imul_px (-720101663/10000000000) (-615477379/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (73066867/1000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (469572407/2000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-130785003/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (535877777/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp250 rp251 h1 h2
  have hx16r : (39186382705762673407/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9805953163384710843/256000000000000000) := imul_nn (39186382705762673407/1024000000000000000) (9805953163384710843/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (596039/1048576) (634809/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (601/1024) (19385/1048576) (by norm_num) hx16
  have hc16r : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8428915947/10000000000) := cos_encl2 _ (601/1024) (isub (4111366741/5000000000) (8428915947/10000000000) (imul_nn (8325113277/10000000000) (1040817019/1250000000) pt189.1 hd16.1 (by norm_num)) (imul_px (-20475959/2000000000) (20475959/2000000000) pt189.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5691873949/10000000000) := sin_encl2 _ (601/1024) (iadd (5383062641/10000000000) (5691873949/10000000000) (imul_nn (5536995121/10000000000) (5537941469/10000000000) pt189.2 hd16.1 (by norm_num)) (imul_px (-481039/31250000) (481039/31250000) pt189.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4111366741/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8428915947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5383062641/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5691873949/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1728615699/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1850413871/10000000000) := imul_nn (1728615699/10000000000) (1850413871/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (565824407/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (124954651/1000000000) := imul_nn (565824407/5000000000) (124954651/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (2459284369/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (2099137953/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8536879/1000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1785424287/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp252 rp253 h1 h2
  have hx17r : (20021610399102621673/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40081469178375949317/1024000000000000000) := imul_nn (20021610399102621673/512000000000000000) (40081469178375949317/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1473869/1048576) (1513139/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (2917/2048) (19635/1048576) (by norm_num) hx17
  have hc17r : (1274062071/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (822407629/5000000000) := cos_encl2 _ (2917/2048) (isub (1274062071/10000000000) (822407629/5000000000) (imul_nn (729655359/5000000000) (1459566611/10000000000) pt256.1 hd17.1 (by norm_num)) (imul_px (-185248647/10000000000) (185248647/10000000000) pt256.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (493192223/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9920240813/10000000000) := sin_encl2 _ (2917/2048) (iadd (493192223/500000000) (9920240813/10000000000) (imul_nn (4945587711/5000000000) (9892909851/10000000000) pt256.2 hd17.1 (by norm_num)) (imul_px (-13665481/5000000000) (13665481/5000000000) pt256.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (1274062071/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (822407629/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (493192223/500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9920240813/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (25885871/1000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (349313793/10000000000) := imul_nn (25885871/1000000000) (349313793/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1002047749/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (65837123/312500000) := imul_nn (1002047749/5000000000) (65837123/312500000) hp17 hs17 (by norm_num)
  have hS17 : (2718143079/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4547589699/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (65295759/312500000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3892212223/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp254 rp255 h1 h2
  have hx18r : (10212767310053037101/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2044504462948485391/51200000000000000) := imul_nn (10212767310053037101/256000000000000000) (2044504462948485391/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (575179/262144) (585269/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (4533/2048) (5045/262144) (by norm_num) hx18
  have hc18r : (-6146716417/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-182421009/312500000) := cos_encl2 _ (4533/2048) (isub (-6146716417/10000000000) (-182421009/312500000) (imul_py (-1498162309/2500000000) (-5991539469/10000000000) pt257.1 hd18.1 (by norm_num)) (imul_px (-154067181/10000000000) (154067181/10000000000) pt257.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7888695857/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8120837221/10000000000) := sin_encl2 _ (4533/2048) (iadd (7888695857/10000000000) (8120837221/10000000000) (imul_nn (8004025277/10000000000) (8005507801/10000000000) pt257.2 hd18.1 (by norm_num)) (imul_nx (-5766471/500000000) (5766471/500000000) pt257.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6146716417/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-182421009/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7888695857/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (8120837221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-253044201/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-287126819/2500000000) := imul_px (-253044201/2000000000) (-287126819/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (194010013/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (208945987/1250000000) := imul_nn (194010013/1250000000) (208945987/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (726461037/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (3399082423/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (455193049/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5563780119/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp259 rp260 h1 h2
  have hx19r : (83230456624071160233/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5206872279785037799/128000000000000000) := imul_nn (83230456624071160233/2048000000000000000) (5206872279785037799/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3083165/1048576) (3124323/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (3031/1024) (20579/1048576) (by norm_num) hx19
  have hc19r : (-1974190667/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4899078833/5000000000) := cos_encl2 _ (3031/1024) (isub (-1974190667/2000000000) (-4899078833/5000000000) (imul_py (-4917751289/5000000000) (-9833608423/10000000000) pt258.1 hd19.1 (by norm_num)) (imul_px (-35450757/10000000000) (35450757/10000000000) pt258.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (1612970739/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1999375147/10000000000) := sin_encl2 _ (3031/1024) (iadd (1612970739/10000000000) (1999375147/10000000000) (imul_nn (902999503/5000000000) (2822417/15625000) pt258.2 hd19.1 (by norm_num)) (imul_nx (-193028267/10000000000) (193028267/10000000000) pt258.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1974190667/2000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4899078833/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (1612970739/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (1999375147/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-493152263/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-935007687/5000000000) := imul_px (-493152263/2500000000) (-935007687/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (307841553/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (24972167/625000000) := imul_nn (307841553/10000000000) (24972167/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-259843489/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (1529067049/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (789877189/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5963334791/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1555465/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1630007/8388608) := rpow_mid 20 (by norm_num) rp262 rp263 h1 h2
  have hx20r : (84680364176524036083/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42380624473980986389/1024000000000000000) := imul_nn (84680364176524036083/2048000000000000000) (42380624473980986389/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (478241/131072) (483423/131072) hx20r (by norm_num)
  have hd20 := dtrig _ (7513/2048) (2591/131072) (by norm_num) hx20
  have hc20r : (-874327721/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1067849211/1250000000) := cos_encl2 _ (7513/2048) (isub (-874327721/1000000000) (-1067849211/1250000000) (imul_py (-216096997/250000000) (-4321095509/5000000000) pt261.1 hd20.1 (by norm_num)) (imul_nx (-9939733/1000000000) (9939733/1000000000) pt261.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-5199124387/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2428200823/5000000000) := sin_encl2 _ (7513/2048) (iadd (-5199124387/10000000000) (-2428200823/5000000000) (imul_py (-5028254233/10000000000) (-25136359/50000000) pt261.2 hd20.1 (by norm_num)) (imul_nx (-85435077/5000000000) (85435077/5000000000) pt261.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-874327721/1000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1067849211/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-5199124387/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2428200823/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-424730869/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-198006877/1250000000) := imul_px (-424730869/2500000000) (-198006877/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-126281517/1250000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-900502537/10000000000) := imul_px (-126281517/1250000000) (-900502537/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1109305227/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-54987967/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2939133809/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (2531416127/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3026713/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (793545/4194304) := rpow_mid 21 (by norm_num) rp265 rp266 h1 h2
  have hx21r : (86059515747101370427/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (269192868290537219/6400000000000000) := imul_nn (86059515747101370427/2048000000000000000) (269192868290537219/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4532083/1048576) (4574349/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (8893/2048) (21133/1048576) (by norm_num) hx21
  have hc21r : (-3805015961/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3428493991/10000000000) := cos_encl2 _ (8893/2048) (isub (-3805015961/10000000000) (-3428493991/10000000000) (imul_py (-3617122281/10000000000) (-3616387671/10000000000) pt264.1 hd21.1 (by norm_num)) (imul_nx (-2348671/125000000) (2348671/125000000) pt264.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9395797443/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-369924203/400000000) := sin_encl2 _ (8893/2048) (iadd (-9395797443/10000000000) (-369924203/400000000) (imul_py (-4661448981/5000000000) (-2330251139/2500000000) pt264.2 hd21.1 (by norm_num)) (imul_nx (-72899481/10000000000) (72899481/10000000000) pt264.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-3805015961/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-3428493991/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9395797443/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-369924203/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-719893311/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-154630353/2500000000) := imul_px (-719893311/10000000000) (-154630353/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-355529217/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-83420753/500000000) := imul_px (-355529217/2000000000) (-83420753/500000000) hp21 hs21 (by norm_num)
  have hS21 : (-587700753/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-673509379/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (290371931/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1697208597/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (294660353/10000000000) (1331509519/10000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (16031139401/10000000000) (23447666037/5000000000) hT hI21 (by norm_num)
  have e3 := icmul (-15117759531/10000000000) (-3247237413/2500000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (1208040223/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (35237891941/10000000000) := iadd (1208040223/10000000000) (35237891941/10000000000) (iadd (8162899877/5000000000) (48226841593/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-5074586519/1250000000) (-1859188439/2000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-384523823/2500000000) (-508150879/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-7466113557/2000000000) (-1751835813/500000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (-5051825013/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (14786360441/5000000000) := isub (-5051825013/10000000000) (14786360441/5000000000) (isub (-40088541273/10000000000) (-7757846903/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (270603117/10000000000) (326201657/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-24558944497/10000000000) (-5756968811/2500000000) hT hi21 (by norm_num)
  have hY := iadd (-1214417069/500000000) (-22701673587/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-9945635421/10000000000) (-4268492371/5000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (182482897/2500000000) (805495883/10000000000) hM hi21 (by norm_num)
  have hYI := isub (-1343891413/1250000000) (-926691633/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-261/1024) (-245/1024) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-477802450657/2500000000) (-1907412550449/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (808725357/625000000) (1726928711/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (117977550397/10000000000) (137586715283/10000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-3069868063/10000000000) (-269857913/1250000000) hwi hi21 (by norm_num)
  have hZ := iadd (57453841167/5000000000) (135427851979/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-310801107/2500000000) (-800342319/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (3977944781/125000000) (169872731163/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-170494333377/5000000000) (-319035924799/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6507429941/5000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (47919474743/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-885748239/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (421028387/125000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6507429941/5000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 21 σ t (35/64) (9/16) (14147/1024) (793545/4194304) (6507429941/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (28321/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (28321/2048) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp148 rp149 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9815310650331689857/1024000000000000000) := imul_nn (4902976581684185529/512000000000000000) (9815310650331689857/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452589/1048576) (3462483/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (4947/1048576) (by norm_num) hx2
  have hc2r : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9871493431/10000000000) := cos_encl2 _ (6753/2048) (isub (-154472531/156250000) (-9871493431/10000000000) (imul_py (-9878922679/10000000000) (-154356449/156250000) pt267.1 hd2.1 (by norm_num)) (imul_nx (-1463861/2000000000) (1463861/2000000000) pt267.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150479011/1000000000) := sin_encl2 _ (6753/2048) (iadd (-1598021471/10000000000) (-150479011/1000000000) (imul_py (-193926803/1250000000) (-1551397157/10000000000) pt267.2 hd2.1 (by norm_num)) (imul_nx (-46607047/10000000000) (46607047/10000000000) pt267.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9871493431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-150479011/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3420417729/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1698434419/2500000000) := imul_px (-3420417729/5000000000) (-1698434419/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1105759091/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1035623367/10000000000) := imul_px (-1105759091/10000000000) (-1035623367/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1579582271/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (801565581/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1105759091/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1035623367/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp151 rp152 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31113798627394720679/2048000000000000000) := imul_nn (7771034023887283583/512000000000000000) (31113798627394720679/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1369119/524288) (1376737/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (3809/524288) (by norm_num) hx3
  have hc3r : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078378979/1250000000) := cos_encl2 _ (5363/2048) (isub (-8699828507/10000000000) (-1078378979/1250000000) (imul_py (-8663544489/10000000000) (-173266317/200000000) pt268.1 hd3.1 (by norm_num)) (imul_px (-18142009/5000000000) (18142009/5000000000) pt268.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (40457903/80000000) := sin_encl2 _ (5363/2048) (iadd (616402899/1250000000) (40457903/80000000) (imul_nn (4994164631/10000000000) (1248574109/2500000000) pt268.2 hd3.1 (by norm_num)) (imul_nx (-62941439/10000000000) (62941439/10000000000) pt268.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078378979/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (40457903/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2426666833/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2385794811/5000000000) := imul_px (-2426666833/5000000000) (-2385794811/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (170465447/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2821258237/10000000000) := imul_nn (170465447/625000000) (2821258237/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-423542281/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-782663649/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1621688061/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (178563487/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp154 rp155 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963062130065080519/102400000000000000) := imul_nn (9805953163374949413/512000000000000000) (1963062130065080519/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317397/1048576) (336939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (9771/1048576) (by norm_num) hx4
  have hc4r : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4772892207/5000000000) := cos_encl2 _ (639/2048) (isub (948816141/1000000000) (4772892207/5000000000) (imul_nn (9516766313/10000000000) (9517179511/10000000000) pt269.1 hd4.1 (by norm_num)) (imul_px (-28604903/10000000000) (28604903/10000000000) pt269.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3158422879/10000000000) := sin_encl2 _ (639/2048) (iadd (745230187/2500000000) (3158422879/10000000000) (imul_nn (122784207/400000000) (767434613/2500000000) pt269.2 hd4.1 (by norm_num)) (imul_px (-88684427/10000000000) (88684427/10000000000) pt269.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4772892207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3158422879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2247004599/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (914107727/2000000000) := imul_nn (2247004599/5000000000) (914107727/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1411894747/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1512258519/10000000000) := imul_nn (1411894747/10000000000) (1512258519/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1399920037/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3005211337/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (379197851/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3297893389/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp157 rp158 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558089111807135179/204800000000000000) := imul_nn (22768718147192013549/1024000000000000000) (4558089111807135179/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3549691/1048576) (3572229/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (11269/1048576) (by norm_num) hx5
  have hc5r : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-965053047/1000000000) := cos_encl2 _ (6955/2048) (isub (-970518269/1000000000) (-965053047/1000000000) (imul_py (-967813603/1000000000) (-967757713/1000000000) pt270.1 hd5.1 (by norm_num)) (imul_nx (-1352333/500000000) (1352333/500000000) pt270.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2412525111/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2620691449/10000000000) (-2412525111/10000000000) (imul_py (-629170237/2500000000) (-629133903/2500000000) pt270.2 hd5.1 (by norm_num)) (imul_nx (-104010501/10000000000) (104010501/10000000000) pt270.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-965053047/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2412525111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4127394977/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-32422949/80000000) := imul_px (-4127394977/10000000000) (-32422949/80000000) hp5 hc5 (by norm_num)
  have hi5 : (-1114520877/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1013172007/10000000000) := imul_px (-1114520877/10000000000) (-1013172007/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1327554903/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-130957161/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1919061931/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1142360691/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp160 rp161 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10148883985606590269/409600000000000000) := imul_nn (25348021211156080787/1024000000000000000) (10148883985606590269/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1547707/262144) (1553989/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (3141/262144) (by norm_num) hx6
  have hc6r : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9376483247/10000000000) := cos_encl2 _ (3029/512) (isub (2322447173/2500000000) (9376483247/10000000000) (imul_nn (9332800973/10000000000) (4666735483/5000000000) pt271.1 hd6.1 (by norm_num)) (imul_nx (-43012281/10000000000) (43012281/10000000000) pt271.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1738830521/5000000000) := sin_encl2 _ (3029/512) (iadd (-3701585359/10000000000) (-1738830521/5000000000) (imul_py (-897438011/2500000000) (-3589494357/10000000000) pt271.2 hd6.1 (by norm_num)) (imul_px (-22366663/2000000000) (22366663/2000000000) pt271.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9376483247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1738830521/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1768086433/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3619489429/10000000000) := imul_nn (1768086433/5000000000) (3619489429/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-285775567/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-20684019/156250000) := imul_px (-285775567/2000000000) (-20684019/156250000) hp6 hs6 (by norm_num)
  have hS6 : (2208617963/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2571832141/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (15318253/312500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (480472083/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp163 rp164 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13777530332855188371/512000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (13777530332855188371/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835889/1048576) (1862799/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (13455/1048576) (by norm_num) hx7
  have hc7r : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1790723789/10000000000) := cos_encl2 _ (903/512) (isub (-2042756621/10000000000) (-1790723789/10000000000) (imul_py (-479204777/2500000000) (-958330651/5000000000) pt272.1 hd7.1 (by norm_num)) (imul_px (-125937513/10000000000) (125937513/10000000000) pt272.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (614947941/625000000) := sin_encl2 _ (903/512) (iadd (9789167009/10000000000) (614947941/625000000) (imul_nn (4906881517/5000000000) (9814571031/10000000000) pt272.2 hd7.1 (by norm_num)) (imul_nx (-983841/400000000) (983841/400000000) pt272.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1790723789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (614947941/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-726538187/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-313644537/5000000000) := imul_px (-726538187/10000000000) (-313644537/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3429137171/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1749726453/5000000000) := imul_nn (3429137171/10000000000) (1749726453/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (46314993/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1944543067/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3919321267/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (278774817/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp166 rp167 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58891863901939869367/2048000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (58891863901939869367/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770295/1048576) (3799113/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (14409/1048576) (by norm_num) hx8
  have hc8r : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8862900193/10000000000) := cos_encl2 _ (231/64) (isub (-8987665891/10000000000) (-8862900193/10000000000) (imul_py (-22314261/25000000) (-2231215421/2500000000) pt273.1 hd8.1 (by norm_num)) (imul_nx (-61961491/10000000000) (61961491/10000000000) pt273.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548250201/1250000000) := sin_encl2 _ (231/64) (iadd (-926346469/2000000000) (-548250201/1250000000) (imul_py (-2254539919/5000000000) (-901730823/2000000000) pt273.2 hd8.1 (by norm_num)) (imul_nx (-122652507/10000000000) (122652507/10000000000) pt273.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8862900193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-548250201/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1488848731/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-722260277/2500000000) := imul_px (-1488848731/5000000000) (-722260277/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-1534536087/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-714852851/5000000000) := imul_px (-1534536087/10000000000) (-714852851/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-747808843/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-944498041/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (119239259/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (303069137/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp169 rp170 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62227597254764320631/2048000000000000000) := imul_nn (7771034023890565687/256000000000000000) (62227597254764320631/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476477/1048576) (5506947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (15235/1048576) (by norm_num) hx9
  have hc9r : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1284282913/2500000000) := cos_encl2 _ (5363/1024) (isub (4885140643/10000000000) (1284282913/2500000000) (imul_nn (626358959/1250000000) (5011400623/10000000000) pt274.1 hd9.1 (by norm_num)) (imul_nx (-125731029/10000000000) (125731029/10000000000) pt274.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85799367/100000000) := sin_encl2 _ (5363/1024) (iadd (-8726473657/10000000000) (-85799367/100000000) (imul_py (-8653661873/10000000000) (-2163187121/2500000000) pt274.2 hd9.1 (by norm_num)) (imul_px (-9101473/1250000000) (9101473/1250000000) pt274.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1284282913/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-85799367/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1494447107/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1598746219/10000000000) := imul_nn (1494447107/10000000000) (1598746219/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2715798953/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2624747683/10000000000) := imul_px (-2715798953/10000000000) (-2624747683/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-1170579/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (327124089/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-331013773/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (405943687/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp172 rp173 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32605756209354819549/1024000000000000000) := imul_nn (3257467131057352717/102400000000000000) (32605756209354819549/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (446711/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (16119/1048576) (by norm_num) hx10
  have hc10r : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1846000669/2000000000) := cos_encl2 _ (841/2048) (isub (9106187671/10000000000) (1846000669/2000000000) (imul_nn (4583776927/5000000000) (4584318581/5000000000) pt275.1 hd10.1 (by norm_num)) (imul_px (-61366183/10000000000) (61366183/10000000000) pt275.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2066473203/5000000000) := sin_encl2 _ (841/2048) (iadd (120330909/312500000) (2066473203/5000000000) (imul_nn (498941489/1250000000) (1996001791/5000000000) pt275.2 hd10.1 (by norm_num)) (imul_px (-17617853/1250000000) (17617853/1250000000) pt275.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1846000669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2066473203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (328990921/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1358069649/5000000000) := imul_nn (328990921/1250000000) (1358069649/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (278230341/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1216213877/10000000000) := imul_nn (278230341/2500000000) (1216213877/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2630756789/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (842596869/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (781907591/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (405539391/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp175 rp176 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67910792020947927423/2048000000000000000) := imul_nn (16961512212132649399/512000000000000000) (67910792020947927423/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (914375/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (8391/524288) (by norm_num) hx11
  have hc11r : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-140756789/1000000000) := cos_encl2 _ (3539/2048) (isub (-1723911243/10000000000) (-140756789/1000000000) (imul_py (-782919919/5000000000) (-313127859/2000000000) pt276.1 hd11.1 (by norm_num)) (imul_px (-31614281/2000000000) (31614281/2000000000) pt276.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950853529/5000000000) := sin_encl2 _ (3539/2048) (iadd (9850320961/10000000000) (4950853529/5000000000) (imul_nn (9875381543/10000000000) (2469161619/2500000000) pt276.2 hd11.1 (by norm_num)) (imul_nx (-12530291/5000000000) (12530291/5000000000) pt276.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-140756789/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4950853529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-120563341/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-193225029/5000000000) := imul_px (-120563341/2500000000) (-193225029/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (676105419/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (692485119/2500000000) := imul_nn (676105419/2500000000) (692485119/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (85940137/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1491968709/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3486329267/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (109802451/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp178 rp179 h1 h2
  have hx12r : (35153974374537580261/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70375041228671238653/2048000000000000000) := imul_nn (35153974374537580261/1024000000000000000) (70375041228671238653/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3055679/1048576) (3090369/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (17345/1048576) (by norm_num) hx12
  have hc12r : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9742398839/10000000000) := cos_encl2 _ (3001/1024) (isub (-61331261/62500000) (-9742398839/10000000000) (imul_py (-9778369191/10000000000) (-611064463/625000000) pt277.1 hd12.1 (by norm_num)) (imul_px (-34632569/10000000000) (34632569/10000000000) pt277.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (563857179/2500000000) := sin_encl2 _ (3001/1024) (iadd (96582243/500000000) (563857179/2500000000) (imul_nn (2093393569/10000000000) (2093680007/10000000000) pt277.2 hd12.1 (by norm_num)) (imul_nx (-161748709/10000000000) (161748709/10000000000) pt277.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9742398839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (563857179/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1310560487/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1276114129/5000000000) := imul_px (-1310560487/5000000000) (-1276114129/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (50603539/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (301220343/5000000000) := imul_nn (50603539/1000000000) (301220343/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-472617549/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (10792729/250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3992364657/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2497269363/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp181 rp182 h1 h2
  have hx13r : (36286338559995094053/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264193075269348003/204800000000000000) := imul_nn (36286338559995094053/1024000000000000000) (7264193075269348003/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4214719/1048576) (4250689/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (17985/1048576) (by norm_num) hx13
  have hc13r : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6120223001/10000000000) := cos_encl2 _ (8267/2048) (isub (-1597197369/2500000000) (-6120223001/10000000000) (imul_py (-6254966269/10000000000) (-6107467/9765625) pt278.1 hd13.1 (by norm_num)) (imul_nx (-133823207/10000000000) (133823207/10000000000) pt278.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1538767383/2000000000) := sin_encl2 _ (8267/2048) (iadd (-7909552843/10000000000) (-1538767383/2000000000) (imul_py (-1950567177/2500000000) (-156022421/200000000) pt278.2 hd13.1 (by norm_num)) (imul_nx (-21456827/2000000000) (21456827/2000000000) pt278.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6120223001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1538767383/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1635446979/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-767806691/5000000000) := imul_px (-1635446979/10000000000) (-767806691/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1012371307/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1930445823/10000000000) := imul_px (-1012371307/5000000000) (-1930445823/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-131754033/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-551952111/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1967622043/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3064092903/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp184 rp185 h1 h2
  have hx14r : (466684300525672313/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9342592829007380099/256000000000000000) := imul_nn (466684300525672313/12800000000000000) (9342592829007380099/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5288479/1048576) (5325281/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (18401/1048576) (by norm_num) hx14
  have hc14r : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (358118519/1000000000) := cos_encl2 _ (10365/2048) (isub (3250803751/10000000000) (358118519/1000000000) (imul_nn (3415731459/10000000000) (1708128741/5000000000) pt279.1 hd14.1 (by norm_num)) (imul_nx (-41231927/2500000000) (41231927/2500000000) pt279.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373478529/400000000) := sin_encl2 _ (10365/2048) (iadd (-2364577789/2500000000) (-373478529/400000000) (imul_py (-587397547/625000000) (-9396913629/10000000000) pt279.2 hd14.1 (by norm_num)) (imul_px (-14987601/2500000000) (14987601/2500000000) pt279.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (358118519/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-373478529/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (195927723/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (440673071/5000000000) := imul_nn (195927723/2500000000) (440673071/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1163866933/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-450195111/2000000000) := imul_px (-1163866933/5000000000) (-450195111/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-331088409/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-347747/15625000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-360111823/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (203279337/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp187 rp188 h1 h2
  have hx15r : (38310786194979680837/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299588631818128939/8000000000000000) := imul_nn (38310786194979680837/1024000000000000000) (299588631818128939/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3143965/524288) (3162851/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (9443/524288) (by norm_num) hx15
  have hc15r : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9689388493/10000000000) := cos_encl2 _ (6159/1024) (isub (959225019/1000000000) (9689388493/10000000000) (imul_nn (301251169/312500000) (385664051/400000000) pt280.1 hd15.1 (by norm_num)) (imul_nx (-23893609/5000000000) (23893609/5000000000) pt280.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239562081/5000000000) := sin_encl2 _ (6159/1024) (iadd (-353358259/1250000000) (-1239562081/5000000000) (imul_py (-2653210293/10000000000) (-2652779941/10000000000) pt280.2 hd15.1 (by norm_num)) (imul_px (-173655779/10000000000) (173655779/10000000000) pt280.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9689388493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1239562081/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (557023579/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2298784033/10000000000) := imul_nn (557023579/2500000000) (2298784033/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-670667153/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-4606821/80000000) := imul_px (-670667153/10000000000) (-4606821/80000000) hp15 hs15 (by norm_num)
  have hS15 : (22593517/250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2076225953/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-32211843/312500000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (237264723/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp190 rp191 h1 h2
  have hx16r : (19611906326756448887/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19630621300644546249/512000000000000000) := imul_nn (19611906326756448887/512000000000000000) (19630621300644546249/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (634511/1048576) (673137/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (19313/1048576) (by norm_num) hx16
  have hc16r : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4112869691/5000000000) := cos_encl2 _ (1277/2048) (isub (4004635069/5000000000) (4112869691/5000000000) (imul_nn (8116816267/10000000000) (8118193253/10000000000) pt281.1 hd16.1 (by norm_num)) (imul_px (-107546129/10000000000) (107546129/10000000000) pt281.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5988610531/10000000000) := sin_encl2 _ (1277/2048) (iadd (2844286643/5000000000) (5988610531/10000000000) (imul_nn (5838096703/10000000000) (2919543557/5000000000) pt281.2 hd16.1 (by norm_num)) (imul_px (-149523417/10000000000) (149523417/10000000000) pt281.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4112869691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5988610531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1796787423/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1885760183/10000000000) := imul_nn (1796787423/10000000000) (1885760183/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (638082919/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (137289583/1000000000) := imul_nn (638082919/5000000000) (137289583/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (2700528103/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (495248267/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (122693431/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1610160553/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp283 rp284 h1 h2
  have hx17r : (10020367294587497393/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80239435117041440631/2048000000000000000) := imul_nn (10020367294587497393/256000000000000000) (80239435117041440631/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (189077/131072) (194027/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (2993/2048) (2475/131072) (by norm_num) hx17
  have hc17r : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (639612781/5000000000) := cos_encl2 _ (2993/2048) (isub (451816211/5000000000) (639612781/5000000000) (imul_nn (1091331693/10000000000) (1091526291/10000000000) pt282.1 hd17.1 (by norm_num)) (imul_px (-187699271/10000000000) (187699271/10000000000) pt282.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992172207/2000000000) := sin_encl2 _ (2993/2048) (iadd (4958933427/5000000000) (1992172207/2000000000) (imul_nn (4969238937/5000000000) (1988050003/2000000000) pt282.2 hd17.1 (by norm_num)) (imul_px (-1030551/500000000) (1030551/500000000) pt282.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (639612781/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1992172207/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (196201619/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (141984661/5000000000) := imul_nn (196201619/10000000000) (141984661/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (430684311/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (17689321/80000000) := imul_nn (430684311/2000000000) (17689321/80000000) hp17 hs17 (by norm_num)
  have hS17 : (1448364861/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2122977729/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2398808417/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1910662839/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1990291621/10000000000) (-333802839/2500000000) hM hS17 (by norm_num)
  have e2 := imul_nn (16570284509/5000000000) (52843635023/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (3335427523/10000000000) (2413739237/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (862142623/250000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (56335902141/10000000000) := iadd (862142623/250000000) (56335902141/10000000000) (iadd (31150277397/10000000000) (51508423667/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (40019565797/10000000000) (58715676039/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-447811603/2500000000) (-552850377/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (7321633287/2000000000) (300718457/80000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (1767729713/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (1493672251/625000000) := isub (1767729713/5000000000) (1493672251/625000000) (isub (41125266551/10000000000) (60506922451/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-6655531/500000000) (-90436683/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (371880551/125000000) (6115469483/2000000000) hT hi17 (by norm_num)
  have hY := iadd (1480866673/500000000) (7621727683/2500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (2710609671/10000000000) (1963450969/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-1036483653/10000000000) (-248148187/2500000000) hM hi17 (by norm_num)
  have hYI := isub (3703202419/10000000000) (4963385591/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2526855469/10000000000) (-612182617/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1914832308293/10000000000) (-191110970497/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4317321777/5000000000) (5401802063/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-54375363233/10000000000) (-1874814091/500000000) hw hr17 (by norm_num)
  have g2 := imul_nn (929701377/5000000000) (2388855267/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-52515960479/10000000000) (-35107426553/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (10588319/625000000) (153394607/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-423401042033/10000000000) (-82308496653/2000000000) hw hi17 (by norm_num)
  have hZI := isub (411711896369/10000000000) (423707831247/10000000000) g3 g4 (by norm_num)
  have hPR2 : (151878547/80000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (41355140183/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (15359811/50000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (1206207699/500000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (151878547/80000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (15359811/50000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (17/32) (69/128) (28321/2048) (465537/2097152) (151878547/80000000) (15359811/50000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (28321/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (28321/2048) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp192 rp193 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9815310650331689857/1024000000000000000) := imul_nn (4902976581684185529/512000000000000000) (9815310650331689857/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452589/1048576) (3462483/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (4947/1048576) (by norm_num) hx2
  have hc2r : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9871493431/10000000000) := cos_encl2 _ (6753/2048) (isub (-154472531/156250000) (-9871493431/10000000000) (imul_py (-9878922679/10000000000) (-154356449/156250000) pt267.1 hd2.1 (by norm_num)) (imul_nx (-1463861/2000000000) (1463861/2000000000) pt267.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150479011/1000000000) := sin_encl2 _ (6753/2048) (iadd (-1598021471/10000000000) (-150479011/1000000000) (imul_py (-193926803/1250000000) (-1551397157/10000000000) pt267.2 hd2.1 (by norm_num)) (imul_nx (-46607047/10000000000) (46607047/10000000000) pt267.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9871493431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-150479011/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6803890841/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6757047637/10000000000) := imul_px (-6803890841/10000000000) (-6757047637/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-17184177/156250000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1030030413/10000000000) := imul_px (-17184177/156250000) (-1030030413/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3196109159/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3242952363/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-17184177/156250000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1030030413/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp194 rp195 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31113798627394720679/2048000000000000000) := imul_nn (7771034023887283583/512000000000000000) (31113798627394720679/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1369119/524288) (1376737/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (3809/524288) (by norm_num) hx3
  have hc3r : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078378979/1250000000) := cos_encl2 _ (5363/2048) (isub (-8699828507/10000000000) (-1078378979/1250000000) (imul_py (-8663544489/10000000000) (-173266317/200000000) pt268.1 hd3.1 (by norm_num)) (imul_px (-18142009/5000000000) (18142009/5000000000) pt268.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (40457903/80000000) := sin_encl2 _ (5363/2048) (iadd (616402899/1250000000) (40457903/80000000) (imul_nn (4994164631/10000000000) (1248574109/2500000000) pt268.2 hd3.1 (by norm_num)) (imul_nx (-62941439/10000000000) (62941439/10000000000) pt268.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078378979/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (40457903/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4811855873/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4730811133/10000000000) := imul_px (-4811855873/10000000000) (-4730811133/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2704138113/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (559429413/2000000000) := imul_nn (2704138113/10000000000) (559429413/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-807873357/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-148785877/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (320870157/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (441779163/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp196 rp197 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963062130065080519/102400000000000000) := imul_nn (9805953163374949413/512000000000000000) (1963062130065080519/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317397/1048576) (336939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (9771/1048576) (by norm_num) hx4
  have hc4r : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4772892207/5000000000) := cos_encl2 _ (639/2048) (isub (948816141/1000000000) (4772892207/5000000000) (imul_nn (9516766313/10000000000) (9517179511/10000000000) pt269.1 hd4.1 (by norm_num)) (imul_px (-28604903/10000000000) (28604903/10000000000) pt269.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3158422879/10000000000) := sin_encl2 _ (639/2048) (iadd (745230187/2500000000) (3158422879/10000000000) (imul_nn (122784207/400000000) (767434613/2500000000) pt269.2 hd4.1 (by norm_num)) (imul_px (-88684427/10000000000) (88684427/10000000000) pt269.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4772892207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3158422879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4445599669/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (180852193/400000000) := imul_nn (4445599669/10000000000) (180852193/400000000) hp4 hc4 (by norm_num)
  have hi4 : (698342899/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1495968481/10000000000) := imul_nn (698342899/5000000000) (1495968481/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (565970591/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (606689211/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3001036583/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3263085133/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp198 rp199 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558089111807135179/204800000000000000) := imul_nn (22768718147192013549/1024000000000000000) (4558089111807135179/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3549691/1048576) (3572229/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (11269/1048576) (by norm_num) hx5
  have hc5r : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-965053047/1000000000) := cos_encl2 _ (6955/2048) (isub (-970518269/1000000000) (-965053047/1000000000) (imul_py (-967813603/1000000000) (-967757713/1000000000) pt270.1 hd5.1 (by norm_num)) (imul_nx (-1352333/500000000) (1352333/500000000) pt270.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2412525111/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2620691449/10000000000) (-2412525111/10000000000) (imul_py (-629170237/2500000000) (-629133903/2500000000) pt270.2 hd5.1 (by norm_num)) (imul_nx (-104010501/10000000000) (104010501/10000000000) pt270.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-965053047/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2412525111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-815164689/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-100055693/250000000) := imul_px (-815164689/2000000000) (-100055693/250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1100595011/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-200102469/2000000000) := imul_px (-1100595011/10000000000) (-200102469/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-124597049/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-193756333/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (475110393/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (565643197/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp200 rp201 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10148883985606590269/409600000000000000) := imul_nn (25348021211156080787/1024000000000000000) (10148883985606590269/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1547707/262144) (1553989/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (3141/262144) (by norm_num) hx6
  have hc6r : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9376483247/10000000000) := cos_encl2 _ (3029/512) (isub (2322447173/2500000000) (9376483247/10000000000) (imul_nn (9332800973/10000000000) (4666735483/5000000000) pt271.1 hd6.1 (by norm_num)) (imul_nx (-43012281/10000000000) (43012281/10000000000) pt271.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1738830521/5000000000) := sin_encl2 _ (3029/512) (iadd (-3701585359/10000000000) (-1738830521/5000000000) (imul_py (-897438011/2500000000) (-3589494357/10000000000) pt271.2 hd6.1 (by norm_num)) (imul_px (-22366663/2000000000) (22366663/2000000000) pt271.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9376483247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1738830521/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3487017963/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1784588041/5000000000) := imul_nn (3487017963/10000000000) (1784588041/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-352253867/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1305375927/10000000000) := imul_px (-352253867/2500000000) (-1305375927/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2241047473/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2600394417/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (61428263/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (957196861/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp202 rp203 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13777530332855188371/512000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (13777530332855188371/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835889/1048576) (1862799/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (13455/1048576) (by norm_num) hx7
  have hc7r : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1790723789/10000000000) := cos_encl2 _ (903/512) (isub (-2042756621/10000000000) (-1790723789/10000000000) (imul_py (-479204777/2500000000) (-958330651/5000000000) pt272.1 hd7.1 (by norm_num)) (imul_px (-125937513/10000000000) (125937513/10000000000) pt272.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (614947941/625000000) := sin_encl2 _ (903/512) (iadd (9789167009/10000000000) (614947941/625000000) (imul_nn (4906881517/5000000000) (9814571031/10000000000) pt272.2 hd7.1 (by norm_num)) (imul_nx (-983841/400000000) (983841/400000000) pt272.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1790723789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (614947941/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-357788289/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-154456237/2500000000) := imul_px (-357788289/5000000000) (-154456237/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (3377400599/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (86166377/250000000) := imul_nn (3377400599/10000000000) (86166377/250000000) hp7 hs7 (by norm_num)
  have hS7 : (305094179/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1982569469/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3868826703/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4403851941/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp204 rp205 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58891863901939869367/2048000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (58891863901939869367/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770295/1048576) (3799113/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (14409/1048576) (by norm_num) hx8
  have hc8r : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8862900193/10000000000) := cos_encl2 _ (231/64) (isub (-8987665891/10000000000) (-8862900193/10000000000) (imul_py (-22314261/25000000) (-2231215421/2500000000) pt273.1 hd8.1 (by norm_num)) (imul_nx (-61961491/10000000000) (61961491/10000000000) pt273.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548250201/1250000000) := sin_encl2 _ (231/64) (iadd (-926346469/2000000000) (-548250201/1250000000) (imul_py (-2254539919/5000000000) (-901730823/2000000000) pt273.2 hd8.1 (by norm_num)) (imul_nx (-122652507/10000000000) (122652507/10000000000) pt273.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8862900193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-548250201/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2929713683/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-88827679/312500000) := imul_px (-2929713683/10000000000) (-88827679/312500000) hp8 hc8 (by norm_num)
  have hi8 : (-754903987/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-281333349/2000000000) := imul_px (-754903987/5000000000) (-281333349/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-351060697/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-859916259/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2359018729/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (749296299/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp206 rp207 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62227597254764320631/2048000000000000000) := imul_nn (7771034023890565687/256000000000000000) (62227597254764320631/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476477/1048576) (5506947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (15235/1048576) (by norm_num) hx9
  have hc9r : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1284282913/2500000000) := cos_encl2 _ (5363/1024) (isub (4885140643/10000000000) (1284282913/2500000000) (imul_nn (626358959/1250000000) (5011400623/10000000000) pt274.1 hd9.1 (by norm_num)) (imul_nx (-125731029/10000000000) (125731029/10000000000) pt274.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85799367/100000000) := sin_encl2 _ (5363/1024) (iadd (-8726473657/10000000000) (-85799367/100000000) (imul_py (-8653661873/10000000000) (-2163187121/2500000000) pt274.2 hd9.1 (by norm_num)) (imul_px (-9101473/1250000000) (9101473/1250000000) pt274.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1284282913/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-85799367/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1469012499/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1571536949/10000000000) := imul_nn (1469012499/10000000000) (1571536949/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2669578417/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1290038013/5000000000) := imul_px (-2669578417/10000000000) (-1290038013/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (64769711/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (71162069/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-38819961/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (41710917/1000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp208 rp209 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32605756209354819549/1024000000000000000) := imul_nn (3257467131057352717/102400000000000000) (32605756209354819549/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (446711/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (16119/1048576) (by norm_num) hx10
  have hc10r : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1846000669/2000000000) := cos_encl2 _ (841/2048) (isub (9106187671/10000000000) (1846000669/2000000000) (imul_nn (4583776927/5000000000) (4584318581/5000000000) pt275.1 hd10.1 (by norm_num)) (imul_px (-61366183/10000000000) (61366183/10000000000) pt275.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2066473203/5000000000) := sin_encl2 _ (841/2048) (iadd (120330909/312500000) (2066473203/5000000000) (imul_nn (498941489/1250000000) (1996001791/5000000000) pt275.2 hd10.1 (by norm_num)) (imul_px (-17617853/1250000000) (17617853/1250000000) pt275.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1846000669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2066473203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (323125601/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2667716101/10000000000) := imul_nn (323125601/1250000000) (2667716101/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (218615993/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (298632819/2500000000) := imul_nn (218615993/2000000000) (298632819/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2649774519/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3379336791/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (782520277/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (805820223/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp210 rp211 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67910792020947927423/2048000000000000000) := imul_nn (16961512212132649399/512000000000000000) (67910792020947927423/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (914375/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (8391/524288) (by norm_num) hx11
  have hc11r : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-140756789/1000000000) := cos_encl2 _ (3539/2048) (isub (-1723911243/10000000000) (-140756789/1000000000) (imul_py (-782919919/5000000000) (-313127859/2000000000) pt276.1 hd11.1 (by norm_num)) (imul_px (-31614281/2000000000) (31614281/2000000000) pt276.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950853529/5000000000) := sin_encl2 _ (3539/2048) (iadd (9850320961/10000000000) (4950853529/5000000000) (imul_nn (9875381543/10000000000) (2469161619/2500000000) pt276.2 hd11.1 (by norm_num)) (imul_nx (-12530291/5000000000) (12530291/5000000000) pt276.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-140756789/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4950853529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-118325789/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-379277821/10000000000) := imul_px (-118325789/2500000000) (-379277821/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (331778693/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (679633191/2500000000) := imul_nn (331778693/1250000000) (679633191/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (2176471363/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (300005897/1000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3436749821/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (433017321/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp212 rp213 h1 h2
  have hx12r : (35153974374537580261/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70375041228671238653/2048000000000000000) := imul_nn (35153974374537580261/1024000000000000000) (70375041228671238653/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3055679/1048576) (3090369/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (17345/1048576) (by norm_num) hx12
  have hc12r : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9742398839/10000000000) := cos_encl2 _ (3001/1024) (isub (-61331261/62500000) (-9742398839/10000000000) (imul_py (-9778369191/10000000000) (-611064463/625000000) pt277.1 hd12.1 (by norm_num)) (imul_px (-34632569/10000000000) (34632569/10000000000) pt277.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (563857179/2500000000) := sin_encl2 _ (3001/1024) (iadd (96582243/500000000) (563857179/2500000000) (imul_nn (2093393569/10000000000) (2093680007/10000000000) pt277.2 hd12.1 (by norm_num)) (imul_nx (-161748709/10000000000) (161748709/10000000000) pt277.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9742398839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (563857179/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1285363559/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-625789651/2500000000) := imul_px (-1285363559/5000000000) (-625789651/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (496306251/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (590858119/10000000000) := imul_nn (496306251/10000000000) (590858119/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-78851151/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (248450183/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (491632009/1250000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4921031329/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp214 rp215 h1 h2
  have hx13r : (36286338559995094053/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264193075269348003/204800000000000000) := imul_nn (36286338559995094053/1024000000000000000) (7264193075269348003/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4214719/1048576) (4250689/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (17985/1048576) (by norm_num) hx13
  have hc13r : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6120223001/10000000000) := cos_encl2 _ (8267/2048) (isub (-1597197369/2500000000) (-6120223001/10000000000) (imul_py (-6254966269/10000000000) (-6107467/9765625) pt278.1 hd13.1 (by norm_num)) (imul_nx (-133823207/10000000000) (133823207/10000000000) pt278.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1538767383/2000000000) := sin_encl2 _ (8267/2048) (iadd (-7909552843/10000000000) (-1538767383/2000000000) (imul_py (-1950567177/2500000000) (-156022421/200000000) pt278.2 hd13.1 (by norm_num)) (imul_nx (-21456827/2000000000) (21456827/2000000000) pt278.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6120223001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1538767383/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-320600157/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1505147999/10000000000) := imul_px (-320600157/2000000000) (-1505147999/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-39691461/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-189214727/1000000000) := imul_px (-39691461/200000000) (-189214727/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-99862827/500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1008247633/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (974241511/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (3028884059/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp216 rp217 h1 h2
  have hx14r : (466684300525672313/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9342592829007380099/256000000000000000) := imul_nn (466684300525672313/12800000000000000) (9342592829007380099/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5288479/1048576) (5325281/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (18401/1048576) (by norm_num) hx14
  have hc14r : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (358118519/1000000000) := cos_encl2 _ (10365/2048) (isub (3250803751/10000000000) (358118519/1000000000) (imul_nn (3415731459/10000000000) (1708128741/5000000000) pt279.1 hd14.1 (by norm_num)) (imul_nx (-41231927/2500000000) (41231927/2500000000) pt279.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373478529/400000000) := sin_encl2 _ (10365/2048) (iadd (-2364577789/2500000000) (-373478529/400000000) (imul_py (-587397547/625000000) (-9396913629/10000000000) pt279.2 hd14.1 (by norm_num)) (imul_px (-14987601/2500000000) (14987601/2500000000) pt279.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (358118519/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-373478529/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (767717887/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (863361041/10000000000) := imul_nn (767717887/10000000000) (863361041/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-5700583/25000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-88201617/400000000) := imul_px (-5700583/25000000) (-88201617/400000000) hp14 hs14 (by norm_num)
  have hS14 : (-1229538653/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-2263853/156250000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-165875089/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (411921817/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp218 rp219 h1 h2
  have hx15r : (38310786194979680837/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299588631818128939/8000000000000000) := imul_nn (38310786194979680837/1024000000000000000) (299588631818128939/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3143965/524288) (3162851/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (9443/524288) (by norm_num) hx15
  have hc15r : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9689388493/10000000000) := cos_encl2 _ (6159/1024) (isub (959225019/1000000000) (9689388493/10000000000) (imul_nn (301251169/312500000) (385664051/400000000) pt280.1 hd15.1 (by norm_num)) (imul_nx (-23893609/5000000000) (23893609/5000000000) pt280.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239562081/5000000000) := sin_encl2 _ (6159/1024) (iadd (-353358259/1250000000) (-1239562081/5000000000) (imul_py (-2653210293/10000000000) (-2652779941/10000000000) pt280.2 hd15.1 (by norm_num)) (imul_px (-173655779/10000000000) (173655779/10000000000) pt280.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9689388493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1239562081/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1090725203/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (450132111/2000000000) := imul_nn (1090725203/5000000000) (450132111/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-656627193/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-17618671/312500000) := imul_px (-656627193/10000000000) (-17618671/312500000) hp15 hs15 (by norm_num)
  have hS15 : (951911753/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2105773963/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-988377371/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (130023081/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp220 rp221 h1 h2
  have hx16r : (19611906326756448887/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19630621300644546249/512000000000000000) := imul_nn (19611906326756448887/512000000000000000) (19630621300644546249/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (634511/1048576) (673137/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (19313/1048576) (by norm_num) hx16
  have hc16r : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4112869691/5000000000) := cos_encl2 _ (1277/2048) (isub (4004635069/5000000000) (4112869691/5000000000) (imul_nn (8116816267/10000000000) (8118193253/10000000000) pt281.1 hd16.1 (by norm_num)) (imul_px (-107546129/10000000000) (107546129/10000000000) pt281.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5988610531/10000000000) := sin_encl2 _ (1277/2048) (iadd (2844286643/5000000000) (5988610531/10000000000) (imul_nn (5838096703/10000000000) (2919543557/5000000000) pt281.2 hd16.1 (by norm_num)) (imul_px (-149523417/10000000000) (149523417/10000000000) pt281.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4112869691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5988610531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (219785743/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (369070451/2000000000) := imul_nn (219785743/1250000000) (369070451/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (624410107/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1343477521/10000000000) := imul_nn (624410107/5000000000) (1343477521/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2710197697/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1975563109/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (260442843/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1603523683/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp285 rp286 h1 h2
  have hx17r : (10020367294587497393/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80239435117041440631/2048000000000000000) := imul_nn (10020367294587497393/256000000000000000) (80239435117041440631/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (189077/131072) (194027/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (2993/2048) (2475/131072) (by norm_num) hx17
  have hc17r : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (639612781/5000000000) := cos_encl2 _ (2993/2048) (isub (451816211/5000000000) (639612781/5000000000) (imul_nn (1091331693/10000000000) (1091526291/10000000000) pt282.1 hd17.1 (by norm_num)) (imul_px (-187699271/10000000000) (187699271/10000000000) pt282.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1992172207/2000000000) := sin_encl2 _ (2993/2048) (iadd (4958933427/5000000000) (1992172207/2000000000) (imul_nn (4969238937/5000000000) (1988050003/2000000000) pt282.2 hd17.1 (by norm_num)) (imul_px (-1030551/500000000) (1030551/500000000) pt282.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (451816211/5000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (639612781/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (4958933427/5000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1992172207/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (23988319/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (6943821/250000000) := imul_nn (23988319/1250000000) (6943821/250000000) hp17 hc17 (by norm_num)
  have hi17 : (421256163/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2162759657/10000000000) := imul_nn (421256163/2000000000) (2162759657/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2902104249/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2114439529/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1183361829/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (188314167/500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1949248941/10000000000) (-1315015987/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (16348652143/5000000000) (52082475817/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (407801423/1250000000) (118044957/250000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (34010466729/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (5548925811/1000000000) := iadd (34010466729/10000000000) (5548925811/1000000000) (iadd (6149611069/2000000000) (5076745983/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (40093817197/10000000000) (58479533107/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-434005307/2500000000) (-1072421657/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (7161354771/2000000000) (36766914169/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (879864937/2000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (76277439/31250000) := isub (879864937/2000000000) (76277439/31250000) (isub (20583119427/5000000000) (12043110867/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1280267/100000000) (-10869707/1250000000) hM hr17 (by norm_num)
  have u2 := imul_nn (29099174501/10000000000) (29907966917/10000000000) hT hi17 (by norm_num)
  have hY := iadd (28971147801/10000000000) (29821009261/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (106050859/400000000) (3840936613/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-99689703/1000000000) (-477204247/5000000000) hM hi17 (by norm_num)
  have hYI := isub (3605679969/10000000000) (4837833643/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1260375977/5000000000) (-2442626953/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-957413102389/5000000000) (-382220720291/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10793304443/10000000000) (1620540619/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-53184841649/10000000000) (-36675330267/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (2273373007/10000000000) (2803871899/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-25455734321/5000000000) (-529241537/156250000) g1 g2 (by norm_num)
  have g3 := imul_nn (25891323/1250000000) (1406593/39062500) hwi hr17 (by norm_num)
  have g4 := imul_py (-414130886587/10000000000) (-201266042561/5000000000) hw hi17 (by norm_num)
  have hZI := isub (201369607853/5000000000) (82898194879/2000000000) g3 g4 (by norm_num)
  have hPR2 : (754015843/400000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (816752953/200000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (494327463/1250000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (12318879499/5000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (754015843/400000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (494327463/1250000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (69/128) (35/64) (28321/2048) (1821383/8388608) (754015843/400000000) (494327463/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (28321/2048) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28321/2048) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp148 rp149 h1 h2
  have hx2r : (9815310650305917747/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (9815310650305917747/1024000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462463/1048576) (3472065/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1693/512) (4801/1048576) (by norm_num) hx2
  have hc2r : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232059843/1250000000) := cos_encl2 _ (1693/512) (isub (-9871627357/10000000000) (-1232059843/1250000000) (imul_py (-2466026187/2500000000) (-9864001353/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-7522609/10000000000) (7522609/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399453897/2500000000) := sin_encl2 _ (1693/512) (iadd (-1688160203/10000000000) (-399453897/2500000000) (imul_py (-1642996507/10000000000) (-410744821/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2822731/625000000) (2822731/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232059843/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-399453897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6830722793/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6783404301/10000000000) := imul_px (-6830722793/10000000000) (-6783404301/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-233626209/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-549822579/5000000000) := imul_px (-233626209/2000000000) (-549822579/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3169277207/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3216595699/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-233626209/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-549822579/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp151 rp152 h1 h2
  have hx3r : (15556899313671574069/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (15556899313671574069/1024000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688367/262144) (692241/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5393/2048) (1937/262144) (by norm_num) hx3
  have hc3r : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2174892751/2500000000) := cos_encl2 _ (5393/2048) (isub (-8771732577/10000000000) (-2174892751/2500000000) (imul_py (-8735771031/10000000000) (-174710651/200000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-17980773/5000000000) (17980773/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (38526617/78125000) := sin_encl2 _ (5393/2048) (iadd (4802175689/10000000000) (38526617/78125000) (imul_nn (4866724901/10000000000) (1216714441/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-16137303/2500000000) (16137303/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2174892751/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (38526617/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2446723231/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-962342171/2000000000) := imul_px (-2446723231/5000000000) (-962342171/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2656071303/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2751061527/10000000000) := imul_nn (2656071303/10000000000) (2751061527/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-344833851/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-398778789/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (743970129/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1651416369/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp154 rp155 h1 h2
  have hx4r : (19630621300625004759/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (19630621300625004759/1024000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (336491/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/512) (9621/1048576) (by norm_num) hx4
  have hc4r : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186238619/1250000000) := cos_encl2 _ (169/512) (isub (1886006667/2000000000) (1186238619/1250000000) (imul_nn (9459772039/10000000000) (1182521281/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1858669/625000000) (1858669/625000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831992319/2500000000) := sin_encl2 _ (169/512) (iadd (394279129/1250000000) (831992319/2500000000) (imul_nn (1620516469/5000000000) (324116937/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-43399953/5000000000) (43399953/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1186238619/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (831992319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2233238597/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1135946341/2500000000) := imul_nn (2233238597/5000000000) (1135946341/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1493983043/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1593437637/10000000000) := imul_nn (1493983043/10000000000) (1593437637/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2742307939/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (11518243/39062500) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2981923301/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1622427003/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp157 rp158 h1 h2
  have hx5r : (45580891118019722607/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (45580891118019722607/2048000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786111/524288) (1797377/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6999/2048) (5633/524288) (by norm_num) hx5
  have hc5r : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592014943/10000000000) := cos_encl2 _ (6999/2048) (isub (-4825552201/5000000000) (-9592014943/10000000000) (imul_py (-9621837349/10000000000) (-2405320499/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-29267053/10000000000) (29267053/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2620477697/10000000000) := sin_encl2 _ (6999/2048) (iadd (-282739079/1000000000) (-2620477697/10000000000) (imul_py (-340501607/1250000000) (-2723855631/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-51688967/5000000000) (51688967/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592014943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2620477697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4104396703/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4028294251/10000000000) := imul_px (-4104396703/10000000000) (-4028294251/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-601212719/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1100504461/10000000000) := imul_px (-601212719/5000000000) (-1100504461/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-340522191/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1079624043/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1779497863/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (428869909/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp160 rp161 h1 h2
  have hx6r : (50744419927981293841/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (50744419927981293841/2048000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1553987/262144) (1560253/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12165/2048) (3133/262144) (by norm_num) hx6
  have hc6r : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728450451/5000000000) := cos_encl2 _ (12165/2048) (isub (9375784733/10000000000) (4728450451/5000000000) (imul_nn (4708003277/5000000000) (9416679081/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-40221821/10000000000) (40221821/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-406581507/1250000000) := sin_encl2 _ (12165/2048) (iadd (-1738989143/5000000000) (-406581507/1250000000) (imul_py (-3365435349/10000000000) (-3365194993/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-112542937/10000000000) (112542937/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4728450451/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-406581507/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (892226849/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (912633019/2500000000) := imul_nn (892226849/2500000000) (912633019/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-53702461/400000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1238127187/10000000000) := imul_px (-53702461/400000000) (-1238127187/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (275852329/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2570908033/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (218468169/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (453111179/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp163 rp164 h1 h2
  have hx7r : (55110121331369067659/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (55110121331369067659/2048000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1862789/1048576) (1890171/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3665/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2042498379/10000000000) := cos_encl2 _ (3665/2048) (isub (-1148797613/5000000000) (-2042498379/10000000000) (imul_py (-1085069647/5000000000) (-2169954311/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-31863983/2500000000) (31863983/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (195800401/200000000) := sin_encl2 _ (3665/2048) (iadd (2433129503/2500000000) (195800401/200000000) (imul_nn (976085299/1000000000) (610105317/625000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-14167489/5000000000) (14167489/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2042498379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (195800401/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-51073469/625000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-357742753/5000000000) := imul_px (-51073469/625000000) (-357742753/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1704646537/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (217623313/625000000) := imul_nn (1704646537/5000000000) (217623313/625000000) hp7 hs7 (by norm_num)
  have hS7 : (173705391/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1855422527/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (961557353/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2194097683/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp166 rp167 h1 h2
  have hx8r : (58891863901888155221/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (58891863901888155221/2048000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3798955/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (931/256) (14421/1048576) (by norm_num) hx8
  have hc8r : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8732909819/10000000000) := cos_encl2 _ (931/256) (isub (-8864434097/10000000000) (-8732909819/10000000000) (imul_py (-8799088031/10000000000) (-1759651177/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-32673033/5000000000) (32673033/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185198537/400000000) := sin_encl2 _ (931/256) (iadd (-4872439391/10000000000) (-185198537/400000000) (imul_py (-1187856521/2500000000) (-1187744183/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-121013307/10000000000) (121013307/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8732909819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185198537/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-146843481/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2846668123/10000000000) := imul_px (-146843481/500000000) (-2846668123/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-64571383/400000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-754614989/5000000000) := imul_px (-64571383/400000000) (-754614989/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-386806623/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-247811399/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2231944837/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (719741347/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp169 rp170 h1 h2
  have hx9r : (15556899313678144541/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (15556899313678144541/512000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5506519/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10785/2048) (15401/1048576) (by norm_num) hx9
  have hc9r : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1345878657/2500000000) := cos_encl2 _ (10785/2048) (isub (5133091259/10000000000) (1345878657/2500000000) (imul_nn (2629009671/5000000000) (1051717309/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-124928083/10000000000) (124928083/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4213783281/5000000000) := sin_encl2 _ (10785/2048) (iadd (-2145738847/2500000000) (-4213783281/5000000000) (imul_py (-8505719697/10000000000) (-8504802253/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-77235691/10000000000) (77235691/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1345878657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4213783281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1570299393/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1675423999/10000000000) := imul_nn (1570299393/10000000000) (1675423999/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-333891761/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1289067541/5000000000) := imul_px (-333891761/1250000000) (-1289067541/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (23072901/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (684178403/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-439189251/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (150415153/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp172 rp173 h1 h2
  have hx10r : (6521151241865786831/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (6521151241865786831/204800000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13947/32768) (14949/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (903/2048) (501/32768) (by norm_num) hx10
  have hc10r : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108852977/10000000000) := cos_encl2 _ (903/2048) (isub (2244323913/2500000000) (9108852977/10000000000) (imul_nn (9042545799/10000000000) (904360283/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-65250147/10000000000) (65250147/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (440596861/1000000000) := sin_encl2 _ (903/2048) (iadd (12902903/31250000) (440596861/1000000000) (imul_nn (4267199377/10000000000) (4267698193/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-138270417/10000000000) (138270417/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9108852977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (440596861/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (259467419/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (536097607/2000000000) := imul_nn (259467419/1000000000) (536097607/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (18646389/156250000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (40517403/312500000) := imul_nn (18646389/156250000) (40517403/312500000) hp10 hs10 (by norm_num)
  have hS10 : (2617747091/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1682333219/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (150835929/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (798693601/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp175 rp176 h1 h2
  have hx11r : (33955396010448064157/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (33955396010448064157/1024000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1827977/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3603/2048) (16759/1048576) (by norm_num) hx11
  have hc11r : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-429108809/2500000000) := cos_encl2 _ (3603/2048) (isub (-2030666051/10000000000) (-429108809/2500000000) (imul_py (-1873670299/10000000000) (-468357747/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19624469/1250000000) (19624469/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2463211483/2500000000) := sin_encl2 _ (3603/2048) (iadd (305990593/312500000) (2463211483/2500000000) (imul_nn (306926411/312500000) (2455724939/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-467909/156250000) (467909/156250000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-429108809/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2463211483/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-284033049/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-471250091/10000000000) := imul_px (-284033049/5000000000) (-471250091/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1344163457/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2756271883/10000000000) := imul_nn (1344163457/5000000000) (2756271883/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (2049680993/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2893416347/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3442506559/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (870731817/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp178 rp179 h1 h2
  have hx12r : (70375041228619411223/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (70375041228619411223/2048000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1545015/524288) (1562313/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6069/2048) (8649/524288) (by norm_num) hx12
  have hc12r : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811036063/10000000000) := cos_encl2 _ (6069/2048) (isub (-987086309/1000000000) (-9811036063/10000000000) (imul_py (-9841619151/10000000000) (-4920140001/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-29243939/10000000000) (29243939/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1935072783/10000000000) := sin_encl2 _ (6069/2048) (iadd (161012391/1000000000) (1935072783/10000000000) (imul_nn (1772477739/10000000000) (886359477/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-162353829/10000000000) (162353829/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9811036063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1935072783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2636576137/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-642552309/2500000000) := imul_px (-2636576137/10000000000) (-642552309/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (421806149/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (51687139/1000000000) := imul_nn (421806149/10000000000) (51687139/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-73361893/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (323207111/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (966078177/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (194821219/400000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp181 rp182 h1 h2
  have hx13r : (72641930752641624279/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (72641930752641624279/2048000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2125339/524288) (2143205/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8337/2048) (8933/524288) (by norm_num) hx13
  have hc13r : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-584731499/1000000000) := cos_encl2 _ (8337/2048) (isub (-3060593913/5000000000) (-584731499/1000000000) (imul_py (-1196937151/2000000000) (-5983817061/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-136502071/10000000000) (136502071/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3954165393/5000000000) := sin_encl2 _ (8337/2048) (iadd (-4056715979/5000000000) (-3954165393/5000000000) (imul_py (-1602292563/2000000000) (-8010299929/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-101969143/10000000000) (101969143/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-584731499/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3954165393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-783472219/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-733569279/5000000000) := imul_px (-783472219/5000000000) (-733569279/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1038466507/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1984264067/10000000000) := imul_px (-1038466507/5000000000) (-1984264067/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1076919791/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1143931447/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (893689847/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (360783301/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp184 rp185 h1 h2
  have hx14r : (934259282900089459/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2337874911873708653/64000000000000000) := imul_nn (934259282900089459/25600000000000000) (2337874911873708653/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2662635/524288) (2681109/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10437/2048) (9237/524288) (by norm_num) hx14
  have hc14r : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (244240857/625000000) := cos_encl2 _ (10437/2048) (isub (3580544299/10000000000) (244240857/625000000) (imul_nn (233994277/625000000) (3744489579/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-163364133/10000000000) (163364133/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9205065099/10000000000) := sin_encl2 _ (10437/2048) (iadd (-291826449/312500000) (-9205065099/10000000000) (imul_py (-9272475279/10000000000) (-2317759047/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-65971089/10000000000) (65971089/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (244240857/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9205065099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (431602733/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (30054399/312500000) := imul_nn (431602733/5000000000) (30054399/312500000) hp14 hc14 (by norm_num)
  have hi14 : (-229823459/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1109588633/5000000000) := imul_px (-229823459/1000000000) (-1109588633/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-322658529/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-182190679/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-31928431/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (333544571/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp187 rp188 h1 h2
  have hx15r : (76694689745389095991/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74968561621944133/2000000000000000) := imul_nn (76694689745389095991/2048000000000000000) (74968561621944133/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3162623/524288) (3181569/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12391/2048) (9473/524288) (by norm_num) hx15
  have hc15r : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442932427/2500000000) := cos_encl2 _ (12391/2048) (isub (9686740743/10000000000) (2442932427/2500000000) (imul_nn (9728441099/10000000000) (1216253669/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-10425089/2500000000) (10425089/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131745437/10000000000) := sin_encl2 _ (12391/2048) (iadd (-248373261/1000000000) (-2131745437/10000000000) (imul_py (-576981847/2500000000) (-2307550659/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-87902611/5000000000) (87902611/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2442932427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2131745437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (450008529/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2318319287/10000000000) := imul_nn (450008529/2000000000) (2318319287/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-589259567/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-495163261/10000000000) := imul_px (-589259567/10000000000) (-495163261/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (959408529/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (66754019/312500000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1100114463/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (171925881/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp190 rp191 h1 h2
  have hx16r : (39261242601263122141/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4912334068629917703/128000000000000000) := imul_nn (39261242601263122141/1024000000000000000) (4912334068629917703/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (336491/524288) (355733/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (169/256) (9621/524288) (by norm_num) hx16
  have hc16r : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8011497503/10000000000) := cos_encl2 _ (169/256) (isub (7785100977/10000000000) (8011497503/10000000000) (imul_nn (493602141/625000000) (30855329/39062500) pt42.1 hd16.1 (by norm_num)) (imul_px (-112533279/10000000000) (112533279/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6277353551/10000000000) := sin_encl2 _ (169/256) (iadd (5986419537/10000000000) (6277353551/10000000000) (imul_nn (153284257/250000000) (766550351/1250000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-144950743/10000000000) (144950743/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8011497503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6277353551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (218312207/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1836644987/10000000000) := imul_nn (218312207/1250000000) (1836644987/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1342984211/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (719545249/5000000000) := imul_nn (1342984211/10000000000) (719545249/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (541181237/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (794554719/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (60717437/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1611016379/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp283 rp284 h1 h2
  have hx17r : (20059858779247367899/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20078982969332745657/512000000000000000) := imul_nn (20059858779247367899/512000000000000000) (20078982969332745657/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (776101/524288) (795739/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1535/1024) (9819/524288) (by norm_num) hx17
  have hc17r : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (903913231/10000000000) := cos_encl2 _ (1535/1024) (isub (106037337/2000000000) (903913231/10000000000) (imul_nn (179246769/2500000000) (17927821/250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-186800391/10000000000) (186800391/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987684591/10000000000) := sin_encl2 _ (1535/1024) (iadd (9959074819/10000000000) (9987684591/10000000000) (imul_nn (9972505093/10000000000) (9974254317/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-6715137/5000000000) (6715137/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (903913231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9987684591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (28779259/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (200655487/10000000000) := imul_nn (28779259/2500000000) (200655487/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1081184427/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2217119561/10000000000) := imul_nn (1081184427/5000000000) (2217119561/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2821023221/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2086714541/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1202619301/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (191406797/500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp287 rp288 h1 h2
  have hx18r : (10232277319418829863/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1024203232410823211/25600000000000000) := imul_nn (10232277319418829863/256000000000000000) (1024203232410823211/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2380547/1048576) (2420989/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4689/2048) (20221/1048576) (by norm_num) hx18
  have hc18r : (-6729615877/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3219057423/5000000000) := cos_encl2 _ (4689/2048) (isub (-6729615877/10000000000) (-3219057423/5000000000) (imul_py (-263379101/400000000) (-3291626599/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-9071147/625000000) (9071147/625000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (29591553/40000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3826620547/5000000000) := sin_encl2 _ (4689/2048) (iadd (29591553/40000000) (3826620547/5000000000) (imul_nn (150497299/200000000) (3763132197/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1269767/100000000) (1269767/100000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6729615877/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3219057423/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (29591553/40000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3826620547/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-724597859/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1355464177/10000000000) := imul_px (-724597859/5000000000) (-1355464177/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (778766203/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (824047347/5000000000) := imul_nn (778766203/5000000000) (824047347/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (1371827503/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (563592981/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (61918297/156250000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2738115317/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp289 rp290 h1 h2
  have hx19r : (83389456328946097179/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2608404880669863779/64000000000000000) := imul_nn (83389456328946097179/2048000000000000000) (2608404880669863779/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1582287/524288) (1602865/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6221/2048) (10289/524288) (by norm_num) hx19
  have hc19r : (-9966345871/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396947469/400000000) := cos_encl2 _ (6221/2048) (isub (-9966345871/10000000000) (-396947469/400000000) (imul_py (-62162337/62500000) (-2486014669/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_px (-20371951/10000000000) (20371951/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (842689731/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1233263339/10000000000) := sin_encl2 _ (6221/2048) (iadd (842689731/10000000000) (1233263339/10000000000) (imul_nn (518938293/5000000000) (259519121/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-39037371/2000000000) (39037371/2000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9966345871/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-396947469/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (842689731/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (1233263339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2085443351/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2029292391/10000000000) := imul_px (-2085443351/10000000000) (-2029292391/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (172321427/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (258058557/10000000000) := imul_nn (172321427/10000000000) (258058557/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-89201981/1250000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (394336257/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (827018487/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5734289191/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-369690241/10000000000) (334507429/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (11436518833/2000000000) (15874573241/2000000000) hT hI19 (by norm_num)
  have e3 := icmul (-39623423669/10000000000) (-38556555429/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (3437896051/2000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (8230163641/2000000000) := iadd (3437896051/2000000000) (8230163641/2000000000) (iadd (14203225981/2500000000) (39853686817/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1975545123/2000000000) (545832237/500000000) hT hS19 (by norm_num)
  have f2 := imul_py (-2687948059/10000000000) (-1906019169/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (3274107113/10000000000) (4903112583/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-12874819029/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (5165242843/5000000000) := isub (-12874819029/10000000000) (5165242843/5000000000) (isub (-3985853223/5000000000) (13604592799/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (935376961/10000000000) (977551571/10000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (1191483187/5000000000) (223249633/625000000) hT hi19 (by norm_num)
  have hY := iadd (663668667/2000000000) (4549545699/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-28866283259/10000000000) (-28062299709/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-120964949/10000000000) (-79429407/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-7196713463/2500000000) (-698533369/250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2526855469/10000000000) (-612182617/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1918480262757/10000000000) (-1914754183291/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (86428833/100000000) (10813903809/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (194279804739/5000000000) (1000220477/25000000) hw hr19 (by norm_num)
  have g2 := imul_nn (74467699/5000000000) (139531021/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (97177136219/2500000000) (200183626421/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-112758919/500000000) (-1753893731/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-1980320993/400000000) (-32995317321/10000000000) hw hi19 (by norm_num)
  have hZI := isub (30740138941/10000000000) (23877065547/5000000000) g3 g4 (by norm_num)
  have hPR2 : (16619569443/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (41247643261/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1230673521/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (6233340139/2500000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (16619569443/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1230673521/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (17/32) (69/128) (7087/512) (219413/1048576) (16619569443/10000000000) (1230673521/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

end RB2_H_c24
end EM

#print axioms EM.RB2_H_c24.tile0
#print axioms EM.RB2_H_c24.tile1
#print axioms EM.RB2_H_c24.tile2
#print axioms EM.RB2_H_c24.tile3
#print axioms EM.RB2_H_c24.tile4
#print axioms EM.RB2_H_c24.tile5
#print axioms EM.RB2_H_c24.tile6
#print axioms EM.RB2_H_c24.tile7
#print axioms EM.RB2_H_c24.tile8
#print axioms EM.RB2_H_c24.tile9
