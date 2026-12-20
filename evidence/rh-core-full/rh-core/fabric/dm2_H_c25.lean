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
namespace RB2_H_c25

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

theorem logb23 : (1567747107964103/500000000000000) ≤ Real.log (((23:ℕ)):ℝ) ∧ Real.log (((23:ℕ)):ℝ) ≤ (3135494215930047/1000000000000000) :=
  log_next 22 (by norm_num) 40 (3091042453357373/1000000000000000) (3091042453359213/1000000000000000) (1567747107964103/500000000000000) (3135494215930047/1000000000000000) logb22.1 logb22.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb24 : (3178053830347001/1000000000000000) ≤ Real.log (((24:ℕ)):ℝ) ∧ Real.log (((24:ℕ)):ℝ) ≤ (3178053830348843/1000000000000000) :=
  log_next 23 (by norm_num) 40 (1567747107964103/500000000000000) (3135494215930047/1000000000000000) (3178053830347001/1000000000000000) (3178053830348843/1000000000000000) logb23.1 logb23.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((-2466026187/2500000000) ≤ Real.cos (1693/512) ∧ Real.cos (1693/512) ≤ (-9864104747/10000000000)) ∧ ((-1642996507/10000000000) ≤ Real.sin (1693/512) ∧ Real.sin (1693/512) ≤ (-821498253/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-8735771031/10000000000) ≤ Real.cos (5393/2048) ∧ Real.cos (5393/2048) ≤ (-873577103/1000000000)) ∧ ((4866857763/10000000000) ≤ Real.sin (5393/2048) ∧ Real.sin (5393/2048) ≤ (1216714441/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9460170247/10000000000) ≤ Real.cos (169/512) ∧ Real.cos (169/512) ≤ (1182521281/1250000000)) ∧ ((3241169369/10000000000) ≤ Real.sin (169/512) ∧ Real.sin (169/512) ≤ (324116937/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9621837349/10000000000) ≤ Real.cos (6999/2048) ∧ Real.cos (6999/2048) ≤ (-2405459337/2500000000)) ∧ ((-340501607/1250000000) ≤ Real.sin (6999/2048) ∧ Real.sin (6999/2048) ≤ (-544802571/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((235416977/250000000) ≤ Real.cos (12165/2048) ∧ Real.cos (12165/2048) ≤ (9416679081/10000000000)) ∧ ((-3365435349/10000000000) ≤ Real.sin (12165/2048) ∧ Real.sin (12165/2048) ≤ (-841358837/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1085069647/5000000000) ≤ Real.cos (3665/2048) ∧ Real.cos (3665/2048) ≤ (-2170139293/10000000000)) ∧ ((9761685071/10000000000) ≤ Real.sin (3665/2048) ∧ Real.sin (3665/2048) ≤ (610105317/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-8799088031/10000000000) ≤ Real.cos (931/256) ∧ Real.cos (931/256) ≤ (-879908803/1000000000)) ∧ ((-1187856521/2500000000) ≤ Real.sin (931/256) ∧ Real.sin (931/256) ≤ (-4751426083/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((328661659/625000000) ≤ Real.cos (10785/2048) ∧ Real.cos (10785/2048) ≤ (1051717309/2000000000)) ∧ ((-8505719697/10000000000) ≤ Real.sin (10785/2048) ∧ Real.sin (10785/2048) ≤ (-531607481/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((9043602829/10000000000) ≤ Real.cos (903/2048) ∧ Real.cos (903/2048) ≤ (904360283/1000000000)) ∧ ((266731137/625000000) ≤ Real.sin (903/2048) ∧ Real.sin (903/2048) ≤ (4267698193/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 70 128 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 69 128 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1873670299/10000000000) ≤ Real.cos (3603/2048) ∧ Real.cos (3603/2048) ≤ (-936835149/5000000000)) ∧ ((1964579951/2000000000) ≤ Real.sin (3603/2048) ∧ Real.sin (3603/2048) ≤ (2455724939/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 70 128 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 69 128 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9841619151/10000000000) ≤ Real.cos (6069/2048) ∧ Real.cos (6069/2048) ≤ (-196832383/200000000)) ∧ ((1772718953/10000000000) ≤ Real.sin (6069/2048) ∧ Real.sin (6069/2048) ≤ (886359477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 70 128 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 69 128 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-1196937151/2000000000) ≤ Real.cos (8337/2048) ∧ Real.cos (8337/2048) ≤ (-2992342877/5000000000)) ∧ ((-1602292563/2000000000) ≤ Real.sin (8337/2048) ∧ Real.sin (8337/2048) ≤ (-4005731407/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 70 128 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 69 128 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1872244789/5000000000) ≤ Real.cos (10437/2048) ∧ Real.cos (10437/2048) ≤ (3744489579/10000000000)) ∧ ((-9272475279/10000000000) ≤ Real.sin (10437/2048) ∧ Real.sin (10437/2048) ≤ (-4636237639/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 70 128 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 69 128 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9730029351/10000000000) ≤ Real.cos (12391/2048) ∧ Real.cos (12391/2048) ≤ (1216253669/1250000000)) ∧ ((-576981847/2500000000) ≤ Real.sin (12391/2048) ∧ Real.sin (12391/2048) ≤ (-2307927387/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 70 128 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 69 128 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((7898964223/10000000000) ≤ Real.cos (169/256) ∧ Real.cos (169/256) ≤ (30855329/39062500)) ∧ ((6132402807/10000000000) ≤ Real.sin (169/256) ∧ Real.sin (169/256) ≤ (766550351/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 70 128 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 16 (by norm_num) (69/128) 69 128 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((717112839/10000000000) ≤ Real.cos (1535/1024) ∧ Real.cos (1535/1024) ≤ (17927821/250000000)) ∧ ((2493563579/2500000000) ≤ Real.sin (1535/1024) ∧ Real.sin (1535/1024) ≤ (9974254317/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (35/64) 70 128 (3563017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1821383/8388608) :=
  rpow_hi 17 (by norm_num) (69/128) 69 128 (1821383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-263379101/400000000) ≤ Real.cos (4689/2048) ∧ Real.cos (4689/2048) ≤ (-1646119381/2500000000)) ∧ ((7526264393/10000000000) ≤ Real.sin (4689/2048) ∧ Real.sin (4689/2048) ≤ (3763132197/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (35/64) 70 128 (3453365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3532237/16777216) :=
  rpow_hi 18 (by norm_num) (69/128) 69 128 (3532237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-62162337/62500000) ≤ Real.cos (6221/2048) ∧ Real.cos (6221/2048) ≤ (-9945973919/10000000000)) ∧ ((1038076483/10000000000) ≤ Real.sin (6221/2048) ∧ Real.sin (6221/2048) ≤ (259519121/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (35/64) 70 128 (1676375/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1715387/8388608) :=
  rpow_hi 19 (by norm_num) (69/128) 69 128 (1715387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-9878922679/10000000000) ≤ Real.cos (6753/2048) ∧ Real.cos (6753/2048) ≤ (-4939461339/5000000000)) ∧ ((-193926803/1250000000) ≤ Real.sin (6753/2048) ∧ Real.sin (6753/2048) ≤ (-1551414423/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-8663544489/10000000000) ≤ Real.cos (5363/2048) ∧ Real.cos (5363/2048) ≤ (-1082943061/1250000000)) ∧ ((998859287/2000000000) ≤ Real.sin (5363/2048) ∧ Real.sin (5363/2048) ≤ (1248574109/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((951717951/1000000000) ≤ Real.cos (639/2048) ∧ Real.cos (639/2048) ≤ (9517179511/10000000000)) ∧ ((3069738451/10000000000) ≤ Real.sin (639/2048) ∧ Real.sin (639/2048) ≤ (767434613/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp61 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp62 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt63 : ((-967813603/1000000000) ≤ Real.cos (6955/2048) ∧ Real.cos (6955/2048) ≤ (-9678136029/10000000000)) ∧ ((-629170237/2500000000) ≤ Real.sin (6955/2048) ∧ Real.sin (6955/2048) ≤ (-2516680947/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp64 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp65 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt66 : ((1866694193/2000000000) ≤ Real.cos (3029/512) ∧ Real.cos (3029/512) ≤ (4666735483/5000000000)) ∧ ((-897438011/2500000000) ≤ Real.sin (3029/512) ∧ Real.sin (3029/512) ≤ (-3589752043/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp67 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp68 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt69 : ((-479204777/2500000000) ≤ Real.cos (903/512) ∧ Real.cos (903/512) ≤ (-1916819107/10000000000)) ∧ ((981457103/1000000000) ≤ Real.sin (903/512) ∧ Real.sin (903/512) ≤ (9814571031/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp70 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp71 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt72 : ((-22314261/25000000) ≤ Real.cos (231/64) ∧ Real.cos (231/64) ≤ (-8925704399/10000000000)) ∧ ((-2254539919/5000000000) ≤ Real.sin (231/64) ∧ Real.sin (231/64) ≤ (-4509079837/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((2505700311/5000000000) ≤ Real.cos (5363/1024) ∧ Real.cos (5363/1024) ≤ (5011400623/10000000000)) ∧ ((-8653661873/10000000000) ≤ Real.sin (5363/1024) ∧ Real.sin (5363/1024) ≤ (-540853867/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 71 128 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 70 128 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((9168637161/10000000000) ≤ Real.cos (841/2048) ∧ Real.cos (841/2048) ≤ (4584318581/5000000000)) ∧ ((3992003581/10000000000) ≤ Real.sin (841/2048) ∧ Real.sin (841/2048) ≤ (1996001791/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 71 128 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 70 128 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((-782919919/5000000000) ≤ Real.cos (3539/2048) ∧ Real.cos (3539/2048) ≤ (-1565839837/10000000000)) ∧ ((395065859/400000000) ≤ Real.sin (3539/2048) ∧ Real.sin (3539/2048) ≤ (2469161619/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 71 128 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 70 128 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-9778369191/10000000000) ≤ Real.cos (3001/1024) ∧ Real.cos (3001/1024) ≤ (-977836919/1000000000)) ∧ ((1046840003/5000000000) ≤ Real.sin (3001/1024) ∧ Real.sin (3001/1024) ≤ (2093680007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 71 128 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 70 128 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((-6254966269/10000000000) ≤ Real.cos (8267/2048) ∧ Real.cos (8267/2048) ≤ (-1563741567/2500000000)) ∧ ((-1950567177/2500000000) ≤ Real.sin (8267/2048) ∧ Real.sin (8267/2048) ≤ (-7802268707/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 71 128 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 70 128 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((3416257481/10000000000) ≤ Real.cos (10365/2048) ∧ Real.cos (10365/2048) ≤ (1708128741/5000000000)) ∧ ((-587397547/625000000) ≤ Real.sin (10365/2048) ∧ Real.sin (10365/2048) ≤ (-9398360751/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 71 128 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 70 128 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((4820800637/5000000000) ≤ Real.cos (6159/1024) ∧ Real.cos (6159/1024) ≤ (385664051/400000000)) ∧ ((-2653210293/10000000000) ≤ Real.sin (6159/1024) ∧ Real.sin (6159/1024) ≤ (-663302573/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 71 128 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 70 128 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((2029548313/2500000000) ≤ Real.cos (1277/2048) ∧ Real.cos (1277/2048) ≤ (8118193253/10000000000)) ∧ ((5839087113/10000000000) ≤ Real.sin (1277/2048) ∧ Real.sin (1277/2048) ≤ (2919543557/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 71 128 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 70 128 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 72 128 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 71 128 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 72 128 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 71 128 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 72 128 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 71 128 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 72 128 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 71 128 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 72 128 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 71 128 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp121 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 72 128 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 71 128 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 72 128 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp124 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 71 128 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 72 128 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((15:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (933893/4194304) :=
  rpow_hi 15 (by norm_num) (71/128) 71 128 (933893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp127 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 72 128 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((16:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (225263/1048576) :=
  rpow_hi 16 (by norm_num) (71/128) 71 128 (225263/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 71 128 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp130 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 70 128 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 72 128 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((17:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1742511/8388608) :=
  rpow_hi 17 (by norm_num) (71/128) 71 128 (1742511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((-492632147/500000000) ≤ Real.cos (3393/1024) ∧ Real.cos (3393/1024) ≤ (-9852642939/10000000000)) ∧ ((-1710387997/10000000000) ≤ Real.sin (3393/1024) ∧ Real.sin (3393/1024) ≤ (-427596999/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt136 : ((-8787546699/10000000000) ≤ Real.cos (5415/2048) ∧ Real.cos (5415/2048) ≤ (-4393773349/5000000000)) ∧ ((1193184369/2500000000) ≤ Real.sin (5415/2048) ∧ Real.sin (5415/2048) ≤ (4772737477/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp137 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt139 : ((9414974631/10000000000) ≤ Real.cos (11/32) ∧ Real.cos (11/32) ≤ (1176871829/1250000000)) ∧ ((337020069/1000000000) ≤ Real.sin (11/32) ∧ Real.sin (11/32) ≤ (3370200691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp140 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt142 : ((-9578101863/10000000000) ≤ Real.cos (7031/2048) ∧ Real.cos (7031/2048) ≤ (-4789050931/5000000000)) ∧ ((-359251929/1250000000) ≤ Real.sin (7031/2048) ∧ Real.sin (7031/2048) ≤ (-2874015431/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp143 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt145 : ((9474379283/10000000000) ≤ Real.cos (12201/2048) ∧ Real.cos (12201/2048) ≤ (2368594821/2500000000)) ∧ ((-3199396381/10000000000) ≤ Real.sin (12201/2048) ∧ Real.sin (12201/2048) ≤ (-159969819/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp146 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt148 : ((-2355626051/10000000000) ≤ Real.cos (463/256) ∧ Real.cos (463/256) ≤ (-47112521/200000000)) ∧ ((1943718353/2000000000) ≤ Real.sin (463/256) ∧ Real.sin (463/256) ≤ (4859295883/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp149 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt151 : ((-8699803253/10000000000) ≤ Real.cos (3745/1024) ∧ Real.cos (3745/1024) ≤ (-2174950813/2500000000)) ∧ ((-1232716091/2500000000) ≤ Real.sin (3745/1024) ∧ Real.sin (3745/1024) ≤ (-4930864363/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp152 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt154 : ((1088839079/2000000000) ≤ Real.cos (5415/1024) ∧ Real.cos (5415/1024) ≤ (1361048849/2500000000)) ∧ ((-2097032673/2500000000) ≤ Real.sin (5415/1024) ∧ Real.sin (5415/1024) ≤ (-8388130691/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp155 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt157 : ((4472736631/5000000000) ≤ Real.cos (949/2048) ∧ Real.cos (949/2048) ≤ (8945473263/10000000000)) ∧ ((4469732443/10000000000) ≤ Real.sin (949/2048) ∧ Real.sin (949/2048) ≤ (1117433111/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp158 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt160 : ((-2108132169/10000000000) ≤ Real.cos (913/512) ∧ Real.cos (913/512) ≤ (-263516521/1250000000)) ∧ ((1955052723/2000000000) ≤ Real.sin (913/512) ∧ Real.sin (913/512) ≤ (76369247/78125000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp161 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt163 : ((-4940980619/5000000000) ≤ Real.cos (6119/2048) ∧ Real.cos (6119/2048) ≤ (-9881961237/10000000000)) ∧ ((1531940631/10000000000) ≤ Real.sin (6119/2048) ∧ Real.sin (6119/2048) ≤ (191492579/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp164 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt166 : ((-5779362551/10000000000) ≤ Real.cos (8389/2048) ∧ Real.cos (8389/2048) ≤ (-115587251/200000000)) ∧ ((-2040204777/2500000000) ≤ Real.sin (8389/2048) ∧ Real.sin (8389/2048) ≤ (-8160819107/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp167 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt169 : ((3983170507/10000000000) ≤ Real.cos (5245/1024) ∧ Real.cos (5245/1024) ≤ (995792627/2500000000)) ∧ ((-9172478003/10000000000) ≤ Real.sin (5245/1024) ∧ Real.sin (5245/1024) ≤ (-4586239001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp170 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt172 : ((305890433/312500000) ≤ Real.cos (6223/1024) ∧ Real.cos (6223/1024) ≤ (9788493857/10000000000)) ∧ ((-204582209/1000000000) ≤ Real.sin (6223/1024) ∧ Real.sin (6223/1024) ≤ (-2045822089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp173 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt175 : ((7728349461/10000000000) ≤ Real.cos (11/16) ∧ Real.cos (11/16) ≤ (3864174731/5000000000)) ∧ ((15865177/25000000) ≤ Real.sin (11/16) ∧ Real.sin (11/16) ≤ (6346070801/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp176 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 65 128 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 64 128 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt178 : ((54908399/1250000000) ≤ Real.cos (3127/2048) ∧ Real.cos (3127/2048) ≤ (439267193/10000000000)) ∧ ((4995173779/5000000000) ≤ Real.sin (3127/2048) ∧ Real.sin (3127/2048) ≤ (9990347559/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp179 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 65 128 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 64 128 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt181 : ((-393801259/400000000) ≤ Real.cos (6795/2048) ∧ Real.cos (6795/2048) ≤ (-4922515737/5000000000)) ∧ ((-175366909/1000000000) ≤ Real.sin (6795/2048) ∧ Real.sin (6795/2048) ≤ (-1753669089/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt182 : ((-8822267261/10000000000) ≤ Real.cos (2715/1024) ∧ Real.cos (2715/1024) ≤ (-441113363/500000000)) ∧ ((4708248123/10000000000) ≤ Real.sin (2715/1024) ∧ Real.sin (2715/1024) ≤ (1177062031/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt183 : ((9383303403/10000000000) ≤ Real.cos (723/2048) ∧ Real.cos (723/2048) ≤ (2345825851/2500000000)) ∧ ((3457400359/10000000000) ≤ Real.sin (723/2048) ∧ Real.sin (723/2048) ≤ (86435009/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt184 : ((-9546676619/10000000000) ≤ Real.cos (7053/2048) ∧ Real.cos (7053/2048) ≤ (-4773338309/5000000000)) ∧ ((-1488368699/5000000000) ≤ Real.sin (7053/2048) ∧ Real.sin (7053/2048) ≤ (-2976737397/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt185 : ((2377805201/2500000000) ≤ Real.cos (12225/2048) ∧ Real.cos (12225/2048) ≤ (1902244161/2000000000)) ∧ ((-1544075679/5000000000) ≤ Real.sin (12225/2048) ∧ Real.sin (12225/2048) ≤ (-3088151357/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt186 : ((-247881347/1000000000) ≤ Real.cos (1865/1024) ∧ Real.cos (1865/1024) ≤ (-2478813469/10000000000)) ∧ ((9687903993/10000000000) ≤ Real.sin (1865/1024) ∧ Real.sin (1865/1024) ≤ (4843951997/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt187 : ((-215789453/250000000) ≤ Real.cos (3759/1024) ∧ Real.cos (3759/1024) ≤ (-8631578119/10000000000)) ∧ ((-5049342449/10000000000) ≤ Real.sin (3759/1024) ∧ Real.sin (3759/1024) ≤ (-315583903/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt188 : ((5566479921/10000000000) ≤ Real.cos (2715/512) ∧ Real.cos (2715/512) ≤ (2783239961/5000000000)) ∧ ((-1661496931/2000000000) ≤ Real.sin (2715/512) ∧ Real.sin (2715/512) ≤ (-4153742327/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt189 : ((2219198497/2500000000) ≤ Real.cos (245/512) ∧ Real.cos (245/512) ≤ (8876793989/10000000000)) ∧ ((2302310171/5000000000) ≤ Real.sin (245/512) ∧ Real.sin (245/512) ≤ (4604620343/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt190 : ((-2260607113/10000000000) ≤ Real.cos (921/512) ∧ Real.cos (921/512) ≤ (-282575889/1250000000)) ∧ ((1948226429/2000000000) ≤ Real.sin (921/512) ∧ Real.sin (921/512) ≤ (4870566073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt191 : ((-2476507729/2500000000) ≤ Real.cos (6153/2048) ∧ Real.cos (6153/2048) ≤ (-1981206183/2000000000)) ∧ ((170960133/1250000000) ≤ Real.sin (6153/2048) ∧ Real.sin (6153/2048) ≤ (273536213/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt192 : ((-2821545007/5000000000) ≤ Real.cos (8423/2048) ∧ Real.cos (8423/2048) ≤ (-5643090013/10000000000)) ∧ ((-4127818283/5000000000) ≤ Real.sin (8423/2048) ∧ Real.sin (8423/2048) ≤ (-1651127313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt193 : ((1035945451/2500000000) ≤ Real.cos (5263/1024) ∧ Real.cos (5263/1024) ≤ (828756361/2000000000)) ∧ ((-142203873/156250000) ≤ Real.sin (5263/1024) ∧ Real.sin (5263/1024) ≤ (-9101047871/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt194 : ((2455963771/2500000000) ≤ Real.cos (12483/2048) ∧ Real.cos (12483/2048) ≤ (1964771017/2000000000)) ∧ ((-1868654939/10000000000) ≤ Real.sin (12483/2048) ∧ Real.sin (12483/2048) ≤ (-934327469/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt195 : ((7609276551/10000000000) ≤ Real.cos (723/1024) ∧ Real.cos (723/1024) ≤ (951159569/1250000000)) ∧ ((6488367311/10000000000) ≤ Real.sin (723/1024) ∧ Real.sin (723/1024) ≤ (405522957/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt196 : ((248953169/10000000000) ≤ Real.cos (1583/1024) ∧ Real.cos (1583/1024) ≤ (24895317/1000000000)) ∧ ((1999380127/2000000000) ≤ Real.sin (1583/1024) ∧ Real.sin (1583/1024) ≤ (2499225159/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt197 : ((-6936946573/10000000000) ≤ Real.cos (4787/2048) ∧ Real.cos (4787/2048) ≤ (-1734236643/2500000000)) ∧ ((3601346007/5000000000) ≤ Real.sin (4787/2048) ∧ Real.sin (4787/2048) ≤ (1440538403/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp198 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 65 128 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 64 128 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt200 : ((-9848437829/10000000000) ≤ Real.cos (6791/2048) ∧ Real.cos (6791/2048) ≤ (-2462109457/2500000000)) ∧ ((-86721859/500000000) ≤ Real.sin (6791/2048) ∧ Real.sin (6791/2048) ≤ (-1734437179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp201 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt203 : ((-1760761681/2000000000) ≤ Real.cos (2711/1024) ∧ Real.cos (2711/1024) ≤ (-2200952101/2500000000)) ∧ ((296417131/625000000) ≤ Real.sin (2711/1024) ∧ Real.sin (2711/1024) ≤ (4742674097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp204 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt206 : ((2350018329/2500000000) ≤ Real.cos (713/2048) ∧ Real.cos (713/2048) ≤ (9400073317/10000000000)) ∧ ((1705771207/5000000000) ≤ Real.sin (713/2048) ∧ Real.sin (713/2048) ≤ (682308483/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp207 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt209 : ((-4781263587/5000000000) ≤ Real.cos (3521/1024) ∧ Real.cos (3521/1024) ≤ (-9562527173/10000000000)) ∧ ((-2925418613/10000000000) ≤ Real.sin (3521/1024) ∧ Real.sin (3521/1024) ≤ (-731354653/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp210 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt212 : ((9492963/10000000) ≤ Real.cos (12213/2048) ∧ Real.cos (12213/2048) ≤ (9492963001/10000000000)) ∧ ((-3143827837/10000000000) ≤ Real.sin (12213/2048) ∧ Real.sin (12213/2048) ≤ (-785956959/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp213 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt215 : ((-120863423/500000000) ≤ Real.cos (3717/2048) ∧ Real.cos (3717/2048) ≤ (-2417268459/10000000000)) ∧ ((1212930421/1250000000) ≤ Real.sin (3717/2048) ∧ Real.sin (3717/2048) ≤ (9703443369/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp216 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt218 : ((-2166473291/2500000000) ≤ Real.cos (469/128) ∧ Real.cos (469/128) ≤ (-8665893163/10000000000)) ∧ ((-4990220003/10000000000) ≤ Real.sin (469/128) ∧ Real.sin (469/128) ≤ (-2495110001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp219 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt221 : ((2752742663/5000000000) ≤ Real.cos (10845/2048) ∧ Real.cos (10845/2048) ≤ (5505485327/10000000000)) ∧ ((-260875987/312500000) ≤ Real.sin (10845/2048) ∧ Real.sin (10845/2048) ≤ (-8348031583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp222 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt224 : ((222757021/250000000) ≤ Real.cos (965/2048) ∧ Real.cos (965/2048) ≤ (8910280841/10000000000)) ∧ ((4539481837/10000000000) ≤ Real.sin (965/2048) ∧ Real.sin (965/2048) ≤ (2269740919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp225 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt227 : ((-136527269/625000000) ≤ Real.cos (917/512) ∧ Real.cos (917/512) ≤ (-2184436303/10000000000)) ∧ ((1951699137/2000000000) ≤ Real.sin (917/512) ∧ Real.sin (917/512) ≤ (4879247843/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp228 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt230 : ((-197886739/200000000) ≤ Real.cos (767/256) ∧ Real.cos (767/256) ≤ (-9894336949/10000000000)) ∧ ((1449860797/10000000000) ≤ Real.sin (767/256) ∧ Real.sin (767/256) ≤ (724930399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp231 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt233 : ((-713927881/1250000000) ≤ Real.cos (4203/1024) ∧ Real.cos (4203/1024) ≤ (-5711423047/10000000000)) ∧ ((-8208510631/10000000000) ≤ Real.sin (4203/1024) ∧ Real.sin (4203/1024) ≤ (-820851063/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp234 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt236 : ((1015908277/2500000000) ≤ Real.cos (2627/512) ∧ Real.cos (2627/512) ≤ (4063633109/10000000000)) ∧ ((-1827423169/2000000000) ≤ Real.sin (2627/512) ∧ Real.sin (2627/512) ≤ (-2284278961/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp237 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp238 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt239 : ((4903526069/5000000000) ≤ Real.cos (12465/2048) ∧ Real.cos (12465/2048) ≤ (9807052139/10000000000)) ∧ ((-195492413/1000000000) ≤ Real.sin (12465/2048) ∧ Real.sin (12465/2048) ≤ (-1954924129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp240 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp241 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt242 : ((3834571521/5000000000) ≤ Real.cos (1427/2048) ∧ Real.cos (1427/2048) ≤ (7669143043/10000000000)) ∧ ((6417495227/10000000000) ≤ Real.sin (1427/2048) ∧ Real.sin (1427/2048) ≤ (1604373807/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp243 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp244 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt245 : ((34656573/1000000000) ≤ Real.cos (1573/1024) ∧ Real.cos (1573/1024) ≤ (346565731/10000000000)) ∧ ((1998798561/2000000000) ≤ Real.sin (1573/1024) ∧ Real.sin (1573/1024) ≤ (4996996403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp246 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 66 128 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp247 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 65 128 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt248 : ((-1373965431/2000000000) ≤ Real.cos (149/64) ∧ Real.cos (149/64) ≤ (-3434913577/5000000000)) ∧ ((3633368783/5000000000) ≤ Real.sin (149/64) ∧ Real.sin (149/64) ≤ (7266737567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp249 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 66 128 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 65 128 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt251 : ((-498946313/500000000) ≤ Real.cos (6301/2048) ∧ Real.cos (6301/2048) ≤ (-9978926259/10000000000)) ∧ ((129773757/2000000000) ≤ Real.sin (6301/2048) ∧ Real.sin (6301/2048) ≤ (324434393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp252 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 66 128 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 65 128 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt254 : ((-3993945041/5000000000) ≤ Real.cos (1939/512) ∧ Real.cos (1939/512) ≤ (-7987890081/10000000000)) ∧ ((-3008056351/5000000000) ≤ Real.sin (1939/512) ∧ Real.sin (1939/512) ≤ (-6016112701/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp255 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 66 128 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 65 128 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt257 : ((-1236955057/5000000000) ≤ Real.cos (9139/2048) ∧ Real.cos (9139/2048) ≤ (-2473910113/10000000000)) ∧ ((-4844578639/5000000000) ≤ Real.sin (9139/2048) ∧ Real.sin (9139/2048) ≤ (-9689157277/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp258 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 66 128 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 65 128 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt260 : ((1921939143/5000000000) ≤ Real.cos (10459/2048) ∧ Real.cos (10459/2048) ≤ (3843878287/10000000000)) ∧ ((-2307929263/2500000000) ≤ Real.sin (10459/2048) ∧ Real.sin (10459/2048) ≤ (-9231717051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp261 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 66 128 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 65 128 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt263 : ((1693947929/2000000000) ≤ Real.cos (1465/256) ∧ Real.cos (1465/256) ≤ (4234869823/5000000000)) ∧ ((-53163437/100000000) ≤ Real.sin (1465/256) ∧ Real.sin (1465/256) ≤ (-5316343699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp264 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (33/64) 66 128 (3331031/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (((23:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3413641/16777216) :=
  rpow_hi 23 (by norm_num) (65/128) 65 128 (3413641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt266 : ((9995850611/10000000000) ≤ Real.cos (59/2048) ∧ Real.cos (59/2048) ≤ (2498962653/2500000000)) ∧ ((28804609/1000000000) ≤ Real.sin (59/2048) ∧ Real.sin (59/2048) ≤ (288046091/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp267 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (33/64) 66 128 (407341/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((24:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (208791/1048576) :=
  rpow_hi 24 (by norm_num) (65/128) 65 128 (208791/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt269 : ((-983635131/1000000000) ≤ Real.cos (6805/2048) ∧ Real.cos (6805/2048) ≤ (-9836351309/10000000000)) ∧ ((-450429859/2500000000) ≤ Real.sin (6805/2048) ∧ Real.sin (6805/2048) ≤ (-360343887/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt270 : ((-8856514561/10000000000) ≤ Real.cos (5445/2048) ∧ Real.cos (5445/2048) ≤ (-1729788/1953125)) ∧ ((4643506201/10000000000) ≤ Real.sin (5445/2048) ∧ Real.sin (5445/2048) ≤ (2321753101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt271 : ((1168853071/1250000000) ≤ Real.cos (371/1024) ∧ Real.cos (371/1024) ≤ (9350824569/10000000000)) ∧ ((708860491/2000000000) ≤ Real.sin (371/1024) ∧ Real.sin (371/1024) ≤ (443037807/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt272 : ((-9514149751/10000000000) ≤ Real.cos (7075/2048) ∧ Real.cos (7075/2048) ≤ (-38056599/40000000)) ∧ ((-769778967/2500000000) ≤ Real.sin (7075/2048) ∧ Real.sin (7075/2048) ≤ (-3079115867/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt273 : ((9546756173/10000000000) ≤ Real.cos (12249/2048) ∧ Real.cos (12249/2048) ≤ (4773378087/5000000000)) ∧ ((-1488241123/5000000000) ≤ Real.sin (12249/2048) ∧ Real.sin (12249/2048) ≤ (-595296449/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt274 : ((-2601601381/10000000000) ≤ Real.cos (939/512) ∧ Real.cos (939/512) ≤ (-130080069/500000000)) ∧ ((9655654833/10000000000) ≤ Real.sin (939/512) ∧ Real.sin (939/512) ≤ (4827827417/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt275 : ((-2140434899/2500000000) ≤ Real.cos (3773/1024) ∧ Real.cos (3773/1024) ≤ (-1712347919/2000000000)) ∧ ((-206675069/400000000) ≤ Real.sin (3773/1024) ∧ Real.sin (3773/1024) ≤ (-1291719181/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt276 : ((1420888303/2500000000) ≤ Real.cos (10889/2048) ∧ Real.cos (10889/2048) ≤ (5683553213/10000000000)) ∧ ((-822783221/1000000000) ≤ Real.sin (10889/2048) ∧ Real.sin (10889/2048) ≤ (-8227832209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt277 : ((8803766151/10000000000) ≤ Real.cos (253/512) ∧ Real.cos (253/512) ≤ (1100470769/1250000000)) ∧ ((296422033/625000000) ≤ Real.sin (253/512) ∧ Real.sin (253/512) ≤ (4742752529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt278 : ((-992678183/1000000000) ≤ Real.cos (3093/1024) ∧ Real.cos (3093/1024) ≤ (-9926781829/10000000000)) ∧ ((603945881/5000000000) ≤ Real.sin (3093/1024) ∧ Real.sin (3093/1024) ≤ (1207891763/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt279 : ((-2750592647/5000000000) ≤ Real.cos (4229/1024) ∧ Real.cos (4229/1024) ≤ (-5501185293/10000000000)) ∧ ((-4175432923/5000000000) ≤ Real.sin (4229/1024) ∧ Real.sin (4229/1024) ≤ (-1670173169/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt280 : ((1074676153/2500000000) ≤ Real.cos (10561/2048) ∧ Real.cos (10561/2048) ≤ (4298704613/10000000000)) ∧ ((-9028905729/10000000000) ≤ Real.sin (10561/2048) ∧ Real.sin (10561/2048) ≤ (-35269163/39062500)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt281 : ((9855183143/10000000000) ≤ Real.cos (12519/2048) ∧ Real.cos (12519/2048) ≤ (1231897893/1250000000)) ∧ ((-1695690189/10000000000) ≤ Real.sin (12519/2048) ∧ Real.sin (12519/2048) ≤ (-423922547/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt282 : ((3745409833/5000000000) ≤ Real.cos (1483/2048) ∧ Real.cos (1483/2048) ≤ (7490819667/10000000000)) ∧ ((6624773257/10000000000) ≤ Real.sin (1483/2048) ∧ Real.sin (1483/2048) ≤ (3312386629/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt283 : ((7928949/1250000000) ≤ Real.cos (801/512) ∧ Real.cos (801/512) ≤ (63431593/10000000000)) ∧ ((9999798819/10000000000) ≤ Real.sin (801/512) ∧ Real.sin (801/512) ≤ (499989941/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt284 : ((-7072841171/10000000000) ≤ Real.cos (2413/1024) ∧ Real.cos (2413/1024) ≤ (-707284117/1000000000)) ∧ ((7069294007/10000000000) ≤ Real.sin (2413/1024) ∧ Real.sin (2413/1024) ≤ (883661751/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt285 : ((-1998730237/2000000000) ≤ Real.cos (6361/2048) ∧ Real.cos (6361/2048) ≤ (-624603199/625000000)) ∧ ((71256161/2000000000) ≤ Real.sin (6361/2048) ∧ Real.sin (6361/2048) ≤ (178140403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp286 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 65 128 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 64 128 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt288 : ((-9828338643/10000000000) ≤ Real.cos (3407/1024) ∧ Real.cos (3407/1024) ≤ (-4914169321/5000000000)) ∧ ((-1844928053/10000000000) ≤ Real.sin (3407/1024) ∧ Real.sin (3407/1024) ≤ (-461232013/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt289 : ((-88880501/100000000) ≤ Real.cos (5459/2048) ∧ Real.cos (5459/2048) ≤ (-8888050099/10000000000)) ∧ ((4582855597/10000000000) ≤ Real.sin (5459/2048) ∧ Real.sin (5459/2048) ≤ (2291427799/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt290 : ((9319312711/10000000000) ≤ Real.cos (95/256) ∧ Real.cos (95/256) ≤ (1164914089/1250000000)) ∧ ((906587371/2500000000) ≤ Real.sin (95/256) ∧ Real.sin (95/256) ≤ (725269897/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt291 : ((-2370131253/2500000000) ≤ Real.cos (7097/2048) ∧ Real.cos (7097/2048) ≤ (-9480525011/10000000000)) ∧ ((-795284757/2500000000) ≤ Real.sin (7097/2048) ∧ Real.sin (7097/2048) ≤ (-3181139027/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt292 : ((9582378003/10000000000) ≤ Real.cos (6137/1024) ∧ Real.cos (6137/1024) ≤ (2395594501/2500000000)) ∧ ((-2859725827/10000000000) ≤ Real.sin (6137/1024) ∧ Real.sin (6137/1024) ≤ (-1429862913/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt293 : ((-2728667839/10000000000) ≤ Real.cos (3783/2048) ∧ Real.cos (3783/2048) ≤ (-1364333919/5000000000)) ∧ ((75160299/78125000) ≤ Real.sin (3783/2048) ∧ Real.sin (3783/2048) ≤ (9620518273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt294 : ((-132660949/156250000) ≤ Real.cos (3787/1024) ∧ Real.cos (3787/1024) ≤ (-1698060147/2000000000)) ∧ ((-5283445223/10000000000) ≤ Real.sin (3787/1024) ∧ Real.sin (3787/1024) ≤ (-2641722611/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt295 : ((290173201/500000000) ≤ Real.cos (10919/2048) ∧ Real.cos (10919/2048) ≤ (5803464021/10000000000)) ∧ ((-8143697279/10000000000) ≤ Real.sin (10919/2048) ∧ Real.sin (10919/2048) ≤ (-4071848639/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt296 : ((109137133/125000000) ≤ Real.cos (1043/2048) ∧ Real.cos (1043/2048) ≤ (8730970641/10000000000)) ∧ ((4875464251/10000000000) ≤ Real.sin (1043/2048) ∧ Real.sin (1043/2048) ≤ (1218866063/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt297 : ((-1284291761/5000000000) ≤ Real.cos (3749/2048) ∧ Real.cos (3749/2048) ≤ (-2568583521/10000000000)) ∧ ((4832245303/5000000000) ≤ Real.sin (3749/2048) ∧ Real.sin (3749/2048) ≤ (9664490607/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt298 : ((-9945465861/10000000000) ≤ Real.cos (1555/512) ∧ Real.cos (1555/512) ≤ (-497273293/500000000)) ∧ ((130366599/1250000000) ≤ Real.sin (1555/512) ∧ Real.sin (1555/512) ≤ (1042932793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt299 : ((-5357673923/10000000000) ≤ Real.cos (8493/2048) ∧ Real.cos (8493/2048) ≤ (-2678836961/5000000000)) ∧ ((-527728513/625000000) ≤ Real.sin (8493/2048) ∧ Real.sin (8493/2048) ≤ (-8443656207/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt300 : ((111418589/250000000) ≤ Real.cos (10597/2048) ∧ Real.cos (10597/2048) ≤ (4456743561/10000000000)) ∧ ((-4475975783/5000000000) ≤ Real.sin (10597/2048) ∧ Real.sin (10597/2048) ≤ (-1790390313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt301 : ((4942104103/5000000000) ≤ Real.cos (3139/512) ∧ Real.cos (3139/512) ≤ (9884208207/10000000000)) ∧ ((-1517375407/10000000000) ≤ Real.sin (3139/512) ∧ Real.sin (3139/512) ≤ (-758687703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt302 : ((3683308351/5000000000) ≤ Real.cos (1521/2048) ∧ Real.cos (1521/2048) ≤ (7366616703/10000000000)) ∧ ((6762614757/10000000000) ≤ Real.sin (1521/2048) ∧ Real.sin (1521/2048) ≤ (3381307379/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt303 : ((-122111823/10000000000) ≤ Real.cos (1621/1024) ∧ Real.cos (1621/1024) ≤ (-61055911/5000000000)) ∧ ((9999254407/10000000000) ≤ Real.sin (1621/1024) ∧ Real.sin (1621/1024) ≤ (1249906801/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt304 : ((-720617099/1000000000) ≤ Real.cos (4865/2048) ∧ Real.cos (4865/2048) ≤ (-7206170989/10000000000)) ∧ ((1733333127/2500000000) ≤ Real.sin (4865/2048) ∧ Real.sin (4865/2048) ≤ (6933332509/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt305 : ((-9998623451/10000000000) ≤ Real.cos (25/8) ∧ Real.cos (25/8) ≤ (-199972469/200000000)) ∧ ((82959461/5000000000) ≤ Real.sin (25/8) ∧ Real.sin (25/8) ≤ (165918923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (28321/2048) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28321/2048) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9815310650305917747/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (9815310650305917747/1024000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462463/1048576) (3472065/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1693/512) (4801/1048576) (by norm_num) hx2
  have hc2r : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232059843/1250000000) := cos_encl2 _ (1693/512) (isub (-9871627357/10000000000) (-1232059843/1250000000) (imul_py (-2466026187/2500000000) (-9864001353/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-7522609/10000000000) (7522609/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399453897/2500000000) := sin_encl2 _ (1693/512) (iadd (-1688160203/10000000000) (-399453897/2500000000) (imul_py (-1642996507/10000000000) (-410744821/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2822731/625000000) (2822731/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232059843/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-399453897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6793832789/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1686692517/2500000000) := imul_px (-6793832789/10000000000) (-1686692517/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-290455609/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-21874129/200000000) := imul_px (-290455609/2500000000) (-21874129/200000000) hp2 hs2 (by norm_num)
  have hS2 : (3206167211/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (813307483/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-290455609/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-21874129/200000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15556899313671574069/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (15556899313671574069/1024000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688367/262144) (692241/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5393/2048) (1937/262144) (by norm_num) hx3
  have hc3r : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2174892751/2500000000) := cos_encl2 _ (5393/2048) (isub (-8771732577/10000000000) (-2174892751/2500000000) (imul_py (-8735771031/10000000000) (-174710651/200000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-17980773/5000000000) (17980773/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (38526617/78125000) := sin_encl2 _ (5393/2048) (iadd (4802175689/10000000000) (38526617/78125000) (imul_nn (4866724901/10000000000) (1216714441/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-16137303/2500000000) (16137303/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2174892751/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (38526617/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-970325171/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4770589487/10000000000) := imul_px (-970325171/2000000000) (-4770589487/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (329171531/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2727550273/10000000000) := imul_nn (329171531/1250000000) (2727550273/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-411364661/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-303471911/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (367887453/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1633843823/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19630621300625004759/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (19630621300625004759/1024000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (336491/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/512) (9621/1048576) (by norm_num) hx4
  have hc4r : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186238619/1250000000) := cos_encl2 _ (169/512) (isub (1886006667/2000000000) (1186238619/1250000000) (imul_nn (9459772039/10000000000) (1182521281/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1858669/625000000) (1858669/625000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831992319/2500000000) := sin_encl2 _ (169/512) (iadd (394279129/1250000000) (831992319/2500000000) (imul_nn (1620516469/5000000000) (324116937/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-43399953/5000000000) (43399953/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1186238619/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (831992319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4418364239/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (224741987/500000000) := imul_nn (4418364239/10000000000) (224741987/500000000) hp4 hc4 (by norm_num)
  have hi4 : (1477889837/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1576273137/10000000000) := imul_nn (1477889837/10000000000) (1576273137/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (554581119/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (595496037/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2949439649/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (20063231/62500000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45580891118019722607/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (45580891118019722607/2048000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786111/524288) (1797377/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6999/2048) (5633/524288) (by norm_num) hx5
  have hc5r : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592014943/10000000000) := cos_encl2 _ (6999/2048) (isub (-4825552201/5000000000) (-9592014943/10000000000) (imul_py (-9621837349/10000000000) (-2405320499/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-29267053/10000000000) (29267053/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2620477697/10000000000) := sin_encl2 _ (6999/2048) (iadd (-282739079/1000000000) (-2620477697/10000000000) (imul_py (-340501607/1250000000) (-2723855631/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-51688967/5000000000) (51688967/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592014943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2620477697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1013278133/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-994490101/2500000000) := imul_px (-1013278133/2500000000) (-994490101/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-118740121/1000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1086753573/10000000000) := imul_px (-118740121/1000000000) (-1086753573/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1280206937/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1000480219/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1762038439/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2123363387/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50744419927981293841/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (50744419927981293841/2048000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1553987/262144) (1560253/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12165/2048) (3133/262144) (by norm_num) hx6
  have hc6r : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728450451/5000000000) := cos_encl2 _ (12165/2048) (isub (9375784733/10000000000) (4728450451/5000000000) (imul_nn (4708003277/5000000000) (9416679081/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-40221821/10000000000) (40221821/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-406581507/1250000000) := sin_encl2 _ (12165/2048) (iadd (-1738989143/5000000000) (-406581507/1250000000) (imul_py (-3365435349/10000000000) (-3365194993/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-112542937/10000000000) (112542937/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4728450451/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-406581507/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (439912183/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1799893607/5000000000) := imul_nn (439912183/1250000000) (1799893607/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1323899013/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-305229121/2500000000) := imul_px (-1323899013/10000000000) (-305229121/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (2239090527/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (519861399/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (219069713/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (902446903/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55110121331369067659/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (55110121331369067659/2048000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1862789/1048576) (1890171/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3665/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2042498379/10000000000) := cos_encl2 _ (3665/2048) (isub (-1148797613/5000000000) (-2042498379/10000000000) (imul_py (-1085069647/5000000000) (-2169954311/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-31863983/2500000000) (31863983/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (195800401/200000000) := sin_encl2 _ (3665/2048) (iadd (2433129503/2500000000) (195800401/200000000) (imul_nn (976085299/1000000000) (610105317/625000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-14167489/5000000000) (14167489/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2042498379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (195800401/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-100605801/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-70469073/1000000000) := imul_px (-100605801/1250000000) (-70469073/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (419731987/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3429438909/10000000000) := imul_nn (419731987/1250000000) (3429438909/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1434244119/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (378923253/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1897997661/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1082971453/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (58891863901888155221/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (58891863901888155221/2048000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3798955/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (931/256) (14421/1048576) (by norm_num) hx8
  have hc8r : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8732909819/10000000000) := cos_encl2 _ (931/256) (isub (-8864434097/10000000000) (-8732909819/10000000000) (imul_py (-8799088031/10000000000) (-1759651177/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-32673033/5000000000) (32673033/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185198537/400000000) := sin_encl2 _ (931/256) (iadd (-4872439391/10000000000) (-185198537/400000000) (imul_py (-1187856521/2500000000) (-1187744183/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-121013307/10000000000) (121013307/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8732909819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185198537/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2889543757/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2800795561/10000000000) := imul_px (-2889543757/10000000000) (-2800795561/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1588271363/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1484909529/10000000000) := imul_px (-1588271363/10000000000) (-1484909529/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-727649819/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-28318103/312500000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2207723959/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2846976283/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15556899313678144541/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (15556899313678144541/512000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5506519/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10785/2048) (15401/1048576) (by norm_num) hx9
  have hc9r : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1345878657/2500000000) := cos_encl2 _ (10785/2048) (isub (5133091259/10000000000) (1345878657/2500000000) (imul_nn (2629009671/5000000000) (1051717309/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-124928083/10000000000) (124928083/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4213783281/5000000000) := sin_encl2 _ (10785/2048) (iadd (-2145738847/2500000000) (-4213783281/5000000000) (imul_py (-8505719697/10000000000) (-8504802253/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-77235691/10000000000) (77235691/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1345878657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4213783281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1543573823/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (82345487/500000000) := imul_nn (1543573823/10000000000) (82345487/500000000) hp9 hc9 (by norm_num)
  have hi9 : (-262567371/1000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2534256743/10000000000) := imul_px (-262567371/1000000000) (-2534256743/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (17654837/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (185182611/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-417949751/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (15635977/500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6521151241865786831/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (6521151241865786831/204800000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13947/32768) (14949/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (903/2048) (501/32768) (by norm_num) hx10
  have hc10r : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108852977/10000000000) := cos_encl2 _ (903/2048) (isub (2244323913/2500000000) (9108852977/10000000000) (imul_nn (9042545799/10000000000) (904360283/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-65250147/10000000000) (65250147/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (440596861/1000000000) := sin_encl2 _ (903/2048) (iadd (12902903/31250000) (440596861/1000000000) (imul_nn (4267199377/10000000000) (4267698193/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-138270417/10000000000) (138270417/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9108852977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (440596861/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (637103947/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2632700427/10000000000) := imul_nn (637103947/2500000000) (2632700427/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (586046631/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (159180243/1250000000) := imul_nn (586046631/5000000000) (159180243/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2636689973/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3373430871/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (754143511/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (396540371/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (33955396010448064157/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (33955396010448064157/1024000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1827977/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3603/2048) (16759/1048576) (by norm_num) hx11
  have hc11r : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-429108809/2500000000) := cos_encl2 _ (3603/2048) (isub (-2030666051/10000000000) (-429108809/2500000000) (imul_py (-1873670299/10000000000) (-468357747/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19624469/1250000000) (19624469/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2463211483/2500000000) := sin_encl2 _ (3603/2048) (iadd (305990593/312500000) (2463211483/2500000000) (imul_nn (306926411/312500000) (2455724939/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-467909/156250000) (467909/156250000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-429108809/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2463211483/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-6969041/125000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-462504027/10000000000) := imul_px (-6969041/125000000) (-462504027/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2638433489/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (338139731/1250000000) := imul_nn (2638433489/10000000000) (338139731/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (2079166693/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (727731711/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3392577/10000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1072819833/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70375041228619411223/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (70375041228619411223/2048000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1545015/524288) (1562313/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6069/2048) (8649/524288) (by norm_num) hx12
  have hc12r : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811036063/10000000000) := cos_encl2 _ (6069/2048) (isub (-987086309/1000000000) (-9811036063/10000000000) (imul_py (-9841619151/10000000000) (-4920140001/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-29243939/10000000000) (29243939/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1935072783/10000000000) := sin_encl2 _ (6069/2048) (iadd (161012391/1000000000) (1935072783/10000000000) (imul_nn (1772477739/10000000000) (886359477/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-162353829/10000000000) (162353829/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9811036063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1935072783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2585885139/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-630198469/2500000000) := imul_px (-2585885139/10000000000) (-630198469/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (413696419/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (101386797/2000000000) := imul_nn (413696419/10000000000) (101386797/2000000000) hp12 hs12 (by norm_num)
  have hS12 : (-253359223/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (48766621/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3806273419/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4798213317/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72641930752641624279/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (72641930752641624279/2048000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2125339/524288) (2143205/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8337/2048) (8933/524288) (by norm_num) hx13
  have hc13r : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-584731499/1000000000) := cos_encl2 _ (8337/2048) (isub (-3060593913/5000000000) (-584731499/1000000000) (imul_py (-1196937151/2000000000) (-5983817061/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-136502071/10000000000) (136502071/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3954165393/5000000000) := sin_encl2 _ (8337/2048) (iadd (-4056715979/5000000000) (-3954165393/5000000000) (imul_py (-1602292563/2000000000) (-8010299929/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-101969143/10000000000) (101969143/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-584731499/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3954165393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-153585729/1000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1438031663/10000000000) := imul_px (-153585729/1000000000) (-1438031663/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2035728027/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-972448901/5000000000) := imul_px (-2035728027/10000000000) (-972448901/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-255321967/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-209579739/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (110659087/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (570663103/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (934259282900089459/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2337874911873708653/64000000000000000) := imul_nn (934259282900089459/25600000000000000) (2337874911873708653/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2662635/524288) (2681109/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10437/2048) (9237/524288) (by norm_num) hx14
  have hc14r : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (244240857/625000000) := cos_encl2 _ (10437/2048) (isub (3580544299/10000000000) (244240857/625000000) (imul_nn (233994277/625000000) (3744489579/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-163364133/10000000000) (163364133/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9205065099/10000000000) := sin_encl2 _ (10437/2048) (iadd (-291826449/312500000) (-9205065099/10000000000) (imul_py (-9272475279/10000000000) (-2317759047/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-65971089/10000000000) (65971089/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (244240857/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9205065099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (422795117/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (471057551/5000000000) := imul_nn (422795117/5000000000) (471057551/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2251335899/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-543472759/2500000000) := imul_px (-2251335899/10000000000) (-543472759/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-598492751/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-105783593/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-480790507/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (679424479/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76694689745389095991/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74968561621944133/2000000000000000) := imul_nn (76694689745389095991/2048000000000000000) (74968561621944133/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3162623/524288) (3181569/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12391/2048) (9473/524288) (by norm_num) hx15
  have hc15r : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442932427/2500000000) := cos_encl2 _ (12391/2048) (isub (9686740743/10000000000) (2442932427/2500000000) (imul_nn (9728441099/10000000000) (1216253669/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-10425089/2500000000) (10425089/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131745437/10000000000) := sin_encl2 _ (12391/2048) (iadd (-248373261/1000000000) (-2131745437/10000000000) (imul_py (-576981847/2500000000) (-2307550659/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-87902611/5000000000) (87902611/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2442932427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2131745437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2202939259/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (567446713/2500000000) := imul_nn (2202939259/10000000000) (567446713/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-576923819/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-96959459/2000000000) := imul_px (-576923819/10000000000) (-96959459/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (1005953757/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2164003259/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-528857163/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (12164199/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39261242601263122141/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4912334068629917703/128000000000000000) := imul_nn (39261242601263122141/1024000000000000000) (4912334068629917703/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (336491/524288) (355733/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (169/256) (9621/524288) (by norm_num) hx16
  have hc16r : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8011497503/10000000000) := cos_encl2 _ (169/256) (isub (7785100977/10000000000) (8011497503/10000000000) (imul_nn (493602141/625000000) (30855329/39062500) pt42.1 hd16.1 (by norm_num)) (imul_px (-112533279/10000000000) (112533279/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6277353551/10000000000) := sin_encl2 _ (169/256) (iadd (5986419537/10000000000) (6277353551/10000000000) (imul_nn (153284257/250000000) (766550351/1250000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-144950743/10000000000) (144950743/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8011497503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6277353551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (213634223/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (359457899/2000000000) := imul_nn (213634223/1250000000) (359457899/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (657103403/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (704126887/5000000000) := imul_nn (657103403/5000000000) (704126887/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2715027541/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1980646377/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (801539/31250000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (801440479/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20059858779247367899/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20078982969332745657/512000000000000000) := imul_nn (20059858779247367899/512000000000000000) (20078982969332745657/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (776101/524288) (795739/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1535/1024) (9819/524288) (by norm_num) hx17
  have hc17r : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (903913231/10000000000) := cos_encl2 _ (1535/1024) (isub (106037337/2000000000) (903913231/10000000000) (imul_nn (179246769/2500000000) (17927821/250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-186800391/10000000000) (186800391/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987684591/10000000000) := sin_encl2 _ (1535/1024) (iadd (9959074819/10000000000) (9987684591/10000000000) (imul_nn (9972505093/10000000000) (9974254317/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-6715137/5000000000) (6715137/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (903913231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9987684591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (56298499/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (9813143/500000000) := imul_nn (56298499/5000000000) (9813143/500000000) hp17 hc17 (by norm_num)
  have hi17 : (264379031/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1084291871/5000000000) := imul_nn (264379031/1250000000) (1084291871/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2827624539/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2078777807/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (296440591/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (37714647/100000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10232277319418829863/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1024203232410823211/25600000000000000) := imul_nn (10232277319418829863/256000000000000000) (1024203232410823211/25600000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2380547/1048576) (2420989/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4689/2048) (20221/1048576) (by norm_num) hx18
  have hc18r : (-6729615877/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3219057423/5000000000) := cos_encl2 _ (4689/2048) (isub (-6729615877/10000000000) (-3219057423/5000000000) (imul_py (-263379101/400000000) (-3291626599/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-9071147/625000000) (9071147/625000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (29591553/40000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3826620547/5000000000) := sin_encl2 _ (4689/2048) (iadd (29591553/40000000) (3826620547/5000000000) (imul_nn (150497299/200000000) (3763132197/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-1269767/100000000) (1269767/100000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-6729615877/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3219057423/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (29591553/40000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3826620547/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-708419031/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-82824977/625000000) := imul_px (-708419031/5000000000) (-82824977/625000000) hp18 hc18 (by norm_num)
  have hi18 : (38068903/250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (80564801/500000000) := imul_nn (38068903/250000000) (80564801/500000000) hp18 hs18 (by norm_num)
  have hS18 : (1410786477/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1416177991/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (243392553/625000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (67284509/125000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (83389456328946097179/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (2608404880669863779/64000000000000000) := imul_nn (83389456328946097179/2048000000000000000) (2608404880669863779/64000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1582287/524288) (1602865/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6221/2048) (10289/524288) (by norm_num) hx19
  have hc19r : (-9966345871/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-396947469/400000000) := cos_encl2 _ (6221/2048) (isub (-9966345871/10000000000) (-396947469/400000000) (imul_py (-62162337/62500000) (-2486014669/2500000000) pt51.1 hd19.1 (by norm_num)) (imul_px (-20371951/10000000000) (20371951/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (842689731/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1233263339/10000000000) := sin_encl2 _ (6221/2048) (iadd (842689731/10000000000) (1233263339/10000000000) (imul_nn (518938293/5000000000) (259519121/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-39037371/2000000000) (39037371/2000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9966345871/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-396947469/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (842689731/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (1233263339/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2038018721/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1983144323/10000000000) := imul_px (-2038018721/10000000000) (-1983144323/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (168402671/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (126095051/5000000000) := imul_nn (168402671/10000000000) (126095051/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-156808061/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (849211659/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4062683519/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2817475411/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-782867/20000000) (289114863/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (14045319817/2500000000) (77997844679/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-38722355699/10000000000) (-37679742137/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (17067490069/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (8121443481/2000000000) := iadd (17067490069/10000000000) (8121443481/2000000000) (iadd (6973730721/1250000000) (39143479771/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1736404263/2000000000) (1469326911/1250000000) hT hS19 (by norm_num)
  have f2 := imul_py (-519472029/2000000000) (-1840903469/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (3199650749/10000000000) (2395805969/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-1454091223/1250000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (2788081171/2500000000) := isub (-1454091223/1250000000) (2788081171/2500000000) (isub (-3420558923/5000000000) (14351975433/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (898612271/10000000000) (187879851/2000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (582193853/2500000000) (1745382083/5000000000) hT hi19 (by norm_num)
  have hY := iadd (3227387683/10000000000) (4430163421/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7052460291/2500000000) (-27424135923/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-29060969/2500000000) (-3815373/500000000) hM hi19 (by norm_num)
  have hYI := isub (-3516691713/1250000000) (-27307892047/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1260375977/5000000000) (-2442626953/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-959237079621/5000000000) (-59835877493/312500000) hm hsq (by norm_num)
  have hwi := imul_nn (86428833/80000000) (12976684571/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (189861089219/5000000000) (390988625229/10000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (181935579/10000000000) (327259141/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (379904114017/10000000000) (39131588437/1000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-264467261/1000000000) (-1071255309/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-48382019391/10000000000) (-8061217273/2500000000) hw hi19 (by norm_num)
  have hZI := isub (14800098241/5000000000) (46239508773/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2064831809/1250000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (40709821303/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1075520831/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (63554741/25000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2064831809/1250000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1075520831/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (69/128) (35/64) (7087/512) (1715387/8388608) (2064831809/1250000000) (1075520831/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (28321/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (28321/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9815310650331689857/1024000000000000000) := imul_nn (4902976581684185529/512000000000000000) (9815310650331689857/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452589/1048576) (3462483/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (4947/1048576) (by norm_num) hx2
  have hc2r : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9871493431/10000000000) := cos_encl2 _ (6753/2048) (isub (-154472531/156250000) (-9871493431/10000000000) (imul_py (-9878922679/10000000000) (-154356449/156250000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-1463861/2000000000) (1463861/2000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150479011/1000000000) := sin_encl2 _ (6753/2048) (iadd (-1598021471/10000000000) (-150479011/1000000000) (imul_py (-193926803/1250000000) (-1551397157/10000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-46607047/10000000000) (46607047/10000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9871493431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-150479011/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6608541/9765625) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1680138971/2500000000) := imul_px (-6608541/9765625) (-1680138971/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-218769571/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-204893537/2000000000) := imul_px (-218769571/2000000000) (-204893537/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3157084/9765625) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (819861029/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-218769571/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-204893537/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31113798627394720679/2048000000000000000) := imul_nn (7771034023887283583/512000000000000000) (31113798627394720679/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1369119/524288) (1376737/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (3809/524288) (by norm_num) hx3
  have hc3r : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078378979/1250000000) := cos_encl2 _ (5363/2048) (isub (-8699828507/10000000000) (-1078378979/1250000000) (imul_py (-8663544489/10000000000) (-173266317/200000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-18142009/5000000000) (18142009/5000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (40457903/80000000) := sin_encl2 _ (5363/2048) (iadd (616402899/1250000000) (40457903/80000000) (imul_nn (4994164631/10000000000) (1248574109/2500000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-62941439/10000000000) (62941439/10000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078378979/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (40457903/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-596341661/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2345190383/5000000000) := imul_px (-596341661/1250000000) (-2345190383/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2681028059/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (346655297/1250000000) := imul_nn (2681028059/10000000000) (346655297/1250000000) hp3 hs3 (by norm_num)
  have hS3 : (-192234909/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-28218733/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (396795051/2500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1748774691/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963062130065080519/102400000000000000) := imul_nn (9805953163374949413/512000000000000000) (1963062130065080519/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317397/1048576) (336939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (9771/1048576) (by norm_num) hx4
  have hc4r : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4772892207/5000000000) := cos_encl2 _ (639/2048) (isub (948816141/1000000000) (4772892207/5000000000) (imul_nn (9516766313/10000000000) (9517179511/10000000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-28604903/10000000000) (28604903/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3158422879/10000000000) := sin_encl2 _ (639/2048) (iadd (745230187/2500000000) (3158422879/10000000000) (imul_nn (122784207/400000000) (767434613/2500000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-88684427/10000000000) (88684427/10000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4772892207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3158422879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1099428033/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4472601297/10000000000) := imul_nn (1099428033/2500000000) (4472601297/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (345410211/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1479853897/10000000000) := imul_nn (345410211/2500000000) (1479853897/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (142991643/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3061664647/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (371102631/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (807157147/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558089111807135179/204800000000000000) := imul_nn (22768718147192013549/1024000000000000000) (4558089111807135179/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3549691/1048576) (3572229/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (11269/1048576) (by norm_num) hx5
  have hc5r : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-965053047/1000000000) := cos_encl2 _ (6955/2048) (isub (-970518269/1000000000) (-965053047/1000000000) (imul_py (-967813603/1000000000) (-967757713/1000000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-1352333/500000000) (1352333/500000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2412525111/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2620691449/10000000000) (-2412525111/10000000000) (imul_py (-629170237/2500000000) (-629133903/2500000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-104010501/10000000000) (104010501/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-965053047/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2412525111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2012447877/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-123506879/312500000) := imul_px (-2012447877/5000000000) (-123506879/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-543421501/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-247002751/2500000000) := imul_px (-543421501/5000000000) (-247002751/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-582531447/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-890555481/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (940989023/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (140038599/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10148883985606590269/409600000000000000) := imul_nn (25348021211156080787/1024000000000000000) (10148883985606590269/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1547707/262144) (1553989/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (3141/262144) (by norm_num) hx6
  have hc6r : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9376483247/10000000000) := cos_encl2 _ (3029/512) (isub (2322447173/2500000000) (9376483247/10000000000) (imul_nn (9332800973/10000000000) (4666735483/5000000000) pt66.1 hd6.1 (by norm_num)) (imul_nx (-43012281/10000000000) (43012281/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1738830521/5000000000) := sin_encl2 _ (3029/512) (iadd (-3701585359/10000000000) (-1738830521/5000000000) (imul_py (-897438011/2500000000) (-3589494357/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_px (-22366663/2000000000) (22366663/2000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9376483247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1738830521/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (687709269/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1759781227/5000000000) := imul_nn (687709269/2000000000) (1759781227/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-347357333/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1287230427/10000000000) := imul_px (-347357333/2500000000) (-1287230427/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2273483451/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2629006973/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (246274357/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (953387157/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13777530332855188371/512000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (13777530332855188371/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835889/1048576) (1862799/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (13455/1048576) (by norm_num) hx7
  have hc7r : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1790723789/10000000000) := cos_encl2 _ (903/512) (isub (-2042756621/10000000000) (-1790723789/10000000000) (imul_py (-479204777/2500000000) (-958330651/5000000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-125937513/10000000000) (125937513/10000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (614947941/625000000) := sin_encl2 _ (903/512) (iadd (9789167009/10000000000) (614947941/625000000) (imul_nn (4906881517/5000000000) (9814571031/10000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-983841/400000000) (983841/400000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1790723789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (614947941/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-704780437/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-608503527/10000000000) := imul_px (-704780437/10000000000) (-608503527/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3326444139/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3394654253/10000000000) := imul_nn (3326444139/10000000000) (3394654253/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (784351507/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1010251723/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3818992853/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (434804141/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58891863901939869367/2048000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (58891863901939869367/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770295/1048576) (3799113/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (14409/1048576) (by norm_num) hx8
  have hc8r : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8862900193/10000000000) := cos_encl2 _ (231/64) (isub (-8987665891/10000000000) (-8862900193/10000000000) (imul_py (-22314261/25000000) (-2231215421/2500000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-61961491/10000000000) (61961491/10000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548250201/1250000000) := sin_encl2 _ (231/64) (iadd (-926346469/2000000000) (-548250201/1250000000) (imul_py (-2254539919/5000000000) (-901730823/2000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-122652507/10000000000) (122652507/10000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8862900193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-548250201/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2882502929/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2796681019/10000000000) := imul_px (-2882502929/10000000000) (-2796681019/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-742739117/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-55359971/400000000) := imul_px (-742739117/5000000000) (-55359971/400000000) hp8 hs8 (by norm_num)
  have hS8 : (-262759983/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-776177573/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2333514619/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (592808427/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62227597254764320631/2048000000000000000) := imul_nn (7771034023890565687/256000000000000000) (62227597254764320631/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476477/1048576) (5506947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (15235/1048576) (by norm_num) hx9
  have hc9r : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1284282913/2500000000) := cos_encl2 _ (5363/1024) (isub (4885140643/10000000000) (1284282913/2500000000) (imul_nn (626358959/1250000000) (5011400623/10000000000) pt75.1 hd9.1 (by norm_num)) (imul_nx (-125731029/10000000000) (125731029/10000000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85799367/100000000) := sin_encl2 _ (5363/1024) (iadd (-8726473657/10000000000) (-85799367/100000000) (imul_py (-8653661873/10000000000) (-2163187121/2500000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-9101473/1250000000) (9101473/1250000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1284282913/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-85799367/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1444010871/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1544790343/10000000000) := imul_nn (1444010871/10000000000) (1544790343/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2624143811/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1268082413/5000000000) := imul_px (-2624143811/10000000000) (-1268082413/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (32552739/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (76861277/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-36328649/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (427877309/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32605756209354819549/1024000000000000000) := imul_nn (3257467131057352717/102400000000000000) (32605756209354819549/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (446711/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (16119/1048576) (by norm_num) hx10
  have hc10r : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1846000669/2000000000) := cos_encl2 _ (841/2048) (isub (9106187671/10000000000) (1846000669/2000000000) (imul_nn (4583776927/5000000000) (4584318581/5000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-61366183/10000000000) (61366183/10000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2066473203/5000000000) := sin_encl2 _ (841/2048) (iadd (120330909/312500000) (2066473203/5000000000) (imul_nn (498941489/1250000000) (1996001791/5000000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-17617853/1250000000) (17617853/1250000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1846000669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2066473203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2538919201/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2620155541/10000000000) := imul_nn (2538919201/10000000000) (2620155541/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (268398119/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1173234941/10000000000) := imul_nn (268398119/2500000000) (1173234941/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2669130157/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3388768311/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (195740821/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (6404449/40000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp82 rp83 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67910792020947927423/2048000000000000000) := imul_nn (16961512212132649399/512000000000000000) (67910792020947927423/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (914375/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (8391/524288) (by norm_num) hx11
  have hc11r : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-140756789/1000000000) := cos_encl2 _ (3539/2048) (isub (-1723911243/10000000000) (-140756789/1000000000) (imul_py (-782919919/5000000000) (-313127859/2000000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-31614281/2000000000) (31614281/2000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950853529/5000000000) := sin_encl2 _ (3539/2048) (iadd (9850320961/10000000000) (4950853529/5000000000) (imul_nn (9875381543/10000000000) (2469161619/2500000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-12530291/5000000000) (12530291/5000000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-140756789/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4950853529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-232259499/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-37223873/1000000000) := imul_px (-232259499/5000000000) (-37223873/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (2604969179/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (533615759/2000000000) := imul_nn (2604969179/10000000000) (533615759/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (2204611159/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (3016529581/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3387932463/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (853838209/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp85 rp86 h1 h2
  have hx12r : (35153974374537580261/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70375041228671238653/2048000000000000000) := imul_nn (35153974374537580261/1024000000000000000) (70375041228671238653/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3055679/1048576) (3090369/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (17345/1048576) (by norm_num) hx12
  have hc12r : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9742398839/10000000000) := cos_encl2 _ (3001/1024) (isub (-61331261/62500000) (-9742398839/10000000000) (imul_py (-9778369191/10000000000) (-611064463/625000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-34632569/10000000000) (34632569/10000000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (563857179/2500000000) := sin_encl2 _ (3001/1024) (iadd (96582243/500000000) (563857179/2500000000) (imul_nn (2093393569/10000000000) (2093680007/10000000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-161748709/10000000000) (161748709/10000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9742398839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (563857179/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2521301857/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1227516287/5000000000) := imul_px (-2521301857/10000000000) (-1227516287/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (486764207/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (23179927/400000000) := imul_nn (486764207/10000000000) (23179927/400000000) hp12 hs12 (by norm_num)
  have hS12 : (-158345349/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (561497007/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (387469667/1000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (242434461/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (36286338559995094053/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264193075269348003/204800000000000000) := imul_nn (36286338559995094053/1024000000000000000) (7264193075269348003/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4214719/1048576) (4250689/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (17985/1048576) (by norm_num) hx13
  have hc13r : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6120223001/10000000000) := cos_encl2 _ (8267/2048) (isub (-1597197369/2500000000) (-6120223001/10000000000) (imul_py (-6254966269/10000000000) (-6107467/9765625) pt87.1 hd13.1 (by norm_num)) (imul_nx (-133823207/10000000000) (133823207/10000000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1538767383/2000000000) := sin_encl2 _ (8267/2048) (iadd (-7909552843/10000000000) (-1538767383/2000000000) (imul_py (-1950567177/2500000000) (-156022421/200000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-21456827/2000000000) (21456827/2000000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6120223001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1538767383/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-785599263/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-36882177/250000000) := imul_px (-785599263/5000000000) (-36882177/250000000) hp13 hc13 (by norm_num)
  have hi13 : (-1945200701/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-927304299/5000000000) := imul_px (-1945200701/10000000000) (-927304299/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-235986153/1250000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-913790073/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1929495969/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1497040311/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp91 rp92 h1 h2
  have hx14r : (466684300525672313/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9342592829007380099/256000000000000000) := imul_nn (466684300525672313/12800000000000000) (9342592829007380099/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5288479/1048576) (5325281/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (18401/1048576) (by norm_num) hx14
  have hc14r : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (358118519/1000000000) := cos_encl2 _ (10365/2048) (isub (3250803751/10000000000) (358118519/1000000000) (imul_nn (3415731459/10000000000) (1708128741/5000000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-41231927/2500000000) (41231927/2500000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373478529/400000000) := sin_encl2 _ (10365/2048) (iadd (-2364577789/2500000000) (-373478529/400000000) (imul_py (-587397547/625000000) (-9396913629/10000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-14987601/2500000000) (14987601/2500000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (358118519/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-373478529/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (752051567/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (845742657/10000000000) := imul_nn (752051567/10000000000) (845742657/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2233701073/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1080021799/5000000000) := imul_px (-2233701073/10000000000) (-1080021799/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1135837657/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-8505927/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-19012819/625000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (26063657/312500000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp94 rp95 h1 h2
  have hx15r : (38310786194979680837/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299588631818128939/8000000000000000) := imul_nn (38310786194979680837/1024000000000000000) (299588631818128939/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3143965/524288) (3162851/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (9443/524288) (by norm_num) hx15
  have hc15r : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9689388493/10000000000) := cos_encl2 _ (6159/1024) (isub (959225019/1000000000) (9689388493/10000000000) (imul_nn (301251169/312500000) (385664051/400000000) pt93.1 hd15.1 (by norm_num)) (imul_nx (-23893609/5000000000) (23893609/5000000000) pt93.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239562081/5000000000) := sin_encl2 _ (6159/1024) (iadd (-353358259/1250000000) (-1239562081/5000000000) (imul_py (-2653210293/10000000000) (-2652779941/10000000000) pt93.2 hd15.1 (by norm_num)) (imul_px (-173655779/10000000000) (173655779/10000000000) pt93.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9689388493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1239562081/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (266972879/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2203544293/10000000000) := imul_nn (266972879/1250000000) (2203544293/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-642881087/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-110398941/2000000000) := imul_px (-642881087/10000000000) (-110398941/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (7999563/80000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2135496877/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-947086191/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (282042319/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp97 rp98 h1 h2
  have hx16r : (19611906326756448887/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19630621300644546249/512000000000000000) := imul_nn (19611906326756448887/512000000000000000) (19630621300644546249/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (634511/1048576) (673137/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (19313/1048576) (by norm_num) hx16
  have hc16r : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4112869691/5000000000) := cos_encl2 _ (1277/2048) (isub (4004635069/5000000000) (4112869691/5000000000) (imul_nn (8116816267/10000000000) (8118193253/10000000000) pt96.1 hd16.1 (by norm_num)) (imul_px (-107546129/10000000000) (107546129/10000000000) pt96.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5988610531/10000000000) := sin_encl2 _ (1277/2048) (iadd (2844286643/5000000000) (5988610531/10000000000) (imul_nn (5838096703/10000000000) (2919543557/5000000000) pt96.2 hd16.1 (by norm_num)) (imul_px (-149523417/10000000000) (149523417/10000000000) pt96.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4112869691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5988610531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (860304697/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1805810183/10000000000) := imul_nn (860304697/5000000000) (1805810183/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (244412099/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1314689583/10000000000) := imul_nn (244412099/2000000000) (1314689583/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2720554769/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (197065353/500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (8592947/312500000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (798365951/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-892952381/5000000000) (-242299409/2000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (1899444081/5000000000) (22080587987/10000000000) hT hI16 (by norm_num)
  have e3 := icmul (860304697/312500000) (1805810183/625000000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (3692841713/1250000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (4976205387/1000000000) := iadd (3692841713/1250000000) (4976205387/1000000000) (iadd (10064917/50000000) (10434545471/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18792816561/5000000000) (13625702789/2500000000) hT hS16 (by norm_num)
  have f2 := imul_py (-90439893/1250000000) (-61224747/5000000000) hM hI16 (by norm_num)
  have f3 := icmul (244412099/125000000) (1314689583/625000000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (2084131161/1250000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (1783668119/500000000) := isub (2084131161/1250000000) (1783668119/500000000) (isub (4713510327/1250000000) (552263303/100000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-40912887/500000000) (-76620887/1000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (8441645421/5000000000) (18180333829/10000000000) hT hi16 (by norm_num)
  have hY := iadd (8032516551/5000000000) (17414124959/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (11885479051/5000000000) (24971850681/10000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-297859359/5000000000) (-272099407/5000000000) hM hi16 (by norm_num)
  have hYI := isub (6078789229/2500000000) (25567569399/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1914818880559/10000000000) (-477774069309/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (3237991333/2500000000) (15125045777/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-21611246457/625000000) (-65765004149/2000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (395702129/2500000000) (1988474013/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-86049283699/2500000000) (-81709136683/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1114263661/5000000000) (2731296169/10000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-251739243561/10000000000) (-46709505251/2000000000) hw hi16 (by norm_num)
  have hZI := isub (235776053577/10000000000) (25447053973/1000000000) g3 g4 (by norm_num)
  have hPR2 : (19042977813/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (40027263639/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (5117264867/10000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (24841151317/10000000000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19042977813/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (5117264867/10000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (35/64) (71/128) (28321/2048) (1841565/8388608) (19042977813/10000000000) (5117264867/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (14147/1024) ≤ t) (h4 : t ≤ (28321/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14147/1024) ≤ t ∧ t ≤ (28321/2048) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp99 rp100 h1 h2
  have hx2r : (4902976581684185529/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9815310650331689857/1024000000000000000) := imul_nn (4902976581684185529/512000000000000000) (9815310650331689857/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3452589/1048576) (3462483/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6753/2048) (4947/1048576) (by norm_num) hx2
  have hc2r : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9871493431/10000000000) := cos_encl2 _ (6753/2048) (isub (-154472531/156250000) (-9871493431/10000000000) (imul_py (-9878922679/10000000000) (-154356449/156250000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-1463861/2000000000) (1463861/2000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-150479011/1000000000) := sin_encl2 _ (6753/2048) (iadd (-1598021471/10000000000) (-150479011/1000000000) (imul_py (-193926803/1250000000) (-1551397157/10000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-46607047/10000000000) (46607047/10000000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-154472531/156250000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9871493431/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1598021471/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-150479011/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6730599711/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1671065163/2500000000) := imul_px (-6730599711/10000000000) (-1671065163/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-1699907/15625000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-203786983/2000000000) := imul_px (-1699907/15625000) (-203786983/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (3269400289/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (828934837/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1699907/15625000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-203786983/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp101 rp102 h1 h2
  have hx3r : (7771034023887283583/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31113798627394720679/2048000000000000000) := imul_nn (7771034023887283583/512000000000000000) (31113798627394720679/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1369119/524288) (1376737/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5363/2048) (3809/524288) (by norm_num) hx3
  have hc3r : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1078378979/1250000000) := cos_encl2 _ (5363/2048) (isub (-8699828507/10000000000) (-1078378979/1250000000) (imul_py (-8663544489/10000000000) (-173266317/200000000) pt57.1 hd3.1 (by norm_num)) (imul_px (-18142009/5000000000) (18142009/5000000000) pt57.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (40457903/80000000) := sin_encl2 _ (5363/2048) (iadd (616402899/1250000000) (40457903/80000000) (imul_nn (4994164631/10000000000) (1248574109/2500000000) pt57.2 hd3.1 (by norm_num)) (imul_nx (-62941439/10000000000) (62941439/10000000000) pt57.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8699828507/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-1078378979/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (616402899/1250000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (40457903/80000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4729961761/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4650295949/10000000000) := imul_px (-4729961761/10000000000) (-4650295949/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2658115523/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1374770879/5000000000) := imul_nn (2658115523/10000000000) (1374770879/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-22821273/156250000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1334556601/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1570175043/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1730606843/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp103 rp104 h1 h2
  have hx4r : (9805953163374949413/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1963062130065080519/102400000000000000) := imul_nn (9805953163374949413/512000000000000000) (1963062130065080519/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (317397/1048576) (336939/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (639/2048) (9771/1048576) (by norm_num) hx4
  have hc4r : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4772892207/5000000000) := cos_encl2 _ (639/2048) (isub (948816141/1000000000) (4772892207/5000000000) (imul_nn (9516766313/10000000000) (9517179511/10000000000) pt60.1 hd4.1 (by norm_num)) (imul_px (-28604903/10000000000) (28604903/10000000000) pt60.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3158422879/10000000000) := sin_encl2 _ (639/2048) (iadd (745230187/2500000000) (3158422879/10000000000) (imul_nn (122784207/400000000) (767434613/2500000000) pt60.2 hd4.1 (by norm_num)) (imul_px (-88684427/10000000000) (88684427/10000000000) pt60.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (948816141/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4772892207/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (745230187/2500000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3158422879/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (21751699/50000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1106105733/2500000000) := imul_nn (21751699/50000000) (1106105733/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1366757753/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (58556523/400000000) := imul_nn (1366757753/10000000000) (58556523/400000000) hp4 hs4 (by norm_num)
  have hS4 : (361222291/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3089866331/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (734233199/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1597259959/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5r : (22768718147192013549/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4558089111807135179/204800000000000000) := imul_nn (22768718147192013549/1024000000000000000) (4558089111807135179/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3549691/1048576) (3572229/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (6955/2048) (11269/1048576) (by norm_num) hx5
  have hc5r : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-965053047/1000000000) := cos_encl2 _ (6955/2048) (isub (-970518269/1000000000) (-965053047/1000000000) (imul_py (-967813603/1000000000) (-967757713/1000000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-1352333/500000000) (1352333/500000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2412525111/10000000000) := sin_encl2 _ (6955/2048) (iadd (-2620691449/10000000000) (-2412525111/10000000000) (imul_py (-629170237/2500000000) (-629133903/2500000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-104010501/10000000000) (104010501/10000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-970518269/1000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-965053047/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-2620691449/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2412525111/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1987302481/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1951418323/5000000000) := imul_px (-1987302481/5000000000) (-1951418323/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-536631487/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-243916421/2500000000) := imul_px (-536631487/5000000000) (-243916421/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-542413317/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-162594063/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (931834911/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1109427117/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp107 rp108 h1 h2
  have hx6r : (25348021211156080787/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10148883985606590269/409600000000000000) := imul_nn (25348021211156080787/1024000000000000000) (10148883985606590269/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1547707/262144) (1553989/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (3029/512) (3141/262144) (by norm_num) hx6
  have hc6r : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9376483247/10000000000) := cos_encl2 _ (3029/512) (isub (2322447173/2500000000) (9376483247/10000000000) (imul_nn (9332800973/10000000000) (4666735483/5000000000) pt66.1 hd6.1 (by norm_num)) (imul_nx (-43012281/10000000000) (43012281/10000000000) pt66.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1738830521/5000000000) := sin_encl2 _ (3029/512) (iadd (-3701585359/10000000000) (-1738830521/5000000000) (imul_py (-897438011/2500000000) (-3589494357/10000000000) pt66.2 hd6.1 (by norm_num)) (imul_px (-22366663/2000000000) (22366663/2000000000) pt66.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2322447173/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9376483247/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3701585359/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1738830521/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3390748597/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3470638487/10000000000) := imul_nn (3390748597/10000000000) (3470638487/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-274023091/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-158667149/1250000000) := imul_px (-274023091/2000000000) (-158667149/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2305921963/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (664417043/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (493554367/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (474758521/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (27528790878672299713/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13777530332855188371/512000000000000000) := imul_nn (27528790878672299713/1024000000000000000) (13777530332855188371/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1835889/1048576) (1862799/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (903/512) (13455/1048576) (by norm_num) hx7
  have hc7r : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1790723789/10000000000) := cos_encl2 _ (903/512) (isub (-2042756621/10000000000) (-1790723789/10000000000) (imul_py (-479204777/2500000000) (-958330651/5000000000) pt69.1 hd7.1 (by norm_num)) (imul_px (-125937513/10000000000) (125937513/10000000000) pt69.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (614947941/625000000) := sin_encl2 _ (903/512) (iadd (9789167009/10000000000) (614947941/625000000) (imul_nn (4906881517/5000000000) (9814571031/10000000000) pt69.2 hd7.1 (by norm_num)) (imul_nx (-983841/400000000) (983841/400000000) pt69.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2042756621/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1790723789/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9789167009/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (614947941/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-347073543/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-599322783/10000000000) := imul_px (-347073543/5000000000) (-599322783/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (1638128353/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3343437523/10000000000) := imul_nn (1638128353/5000000000) (3343437523/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1611774877/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (2058345389/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3769811073/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (858590913/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp111 rp112 h1 h2
  have hx8r : (29417859490131412447/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (58891863901939869367/2048000000000000000) := imul_nn (29417859490131412447/1024000000000000000) (58891863901939869367/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3770295/1048576) (3799113/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (231/64) (14409/1048576) (by norm_num) hx8
  have hc8r : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8862900193/10000000000) := cos_encl2 _ (231/64) (isub (-8987665891/10000000000) (-8862900193/10000000000) (imul_py (-22314261/25000000) (-2231215421/2500000000) pt72.1 hd8.1 (by norm_num)) (imul_nx (-61961491/10000000000) (61961491/10000000000) pt72.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548250201/1250000000) := sin_encl2 _ (231/64) (iadd (-926346469/2000000000) (-548250201/1250000000) (imul_py (-2254539919/5000000000) (-901730823/2000000000) pt72.2 hd8.1 (by norm_num)) (imul_nx (-122652507/10000000000) (122652507/10000000000) pt72.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8987665891/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8862900193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-926346469/2000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-548250201/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1418026707/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-85987947/312500000) := imul_px (-1418026707/5000000000) (-85987947/312500000) hp8 hc8 (by norm_num)
  have hi8 : (-1461540793/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-680848509/5000000000) := imul_px (-1461540793/10000000000) (-680848509/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1224278537/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-138653783/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (57706757/250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2931257547/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp113 rp114 h1 h2
  have hx9r : (7771034023890565687/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62227597254764320631/2048000000000000000) := imul_nn (7771034023890565687/256000000000000000) (62227597254764320631/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5476477/1048576) (5506947/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (5363/1024) (15235/1048576) (by norm_num) hx9
  have hc9r : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1284282913/2500000000) := cos_encl2 _ (5363/1024) (isub (4885140643/10000000000) (1284282913/2500000000) (imul_nn (626358959/1250000000) (5011400623/10000000000) pt75.1 hd9.1 (by norm_num)) (imul_nx (-125731029/10000000000) (125731029/10000000000) pt75.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-85799367/100000000) := sin_encl2 _ (5363/1024) (iadd (-8726473657/10000000000) (-85799367/100000000) (imul_py (-8653661873/10000000000) (-2163187121/2500000000) pt75.2 hd9.1 (by norm_num)) (imul_px (-9101473/1250000000) (9101473/1250000000) pt75.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (4885140643/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1284282913/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8726473657/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-85799367/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (354858663/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (379624763/2500000000) := imul_nn (354858663/2500000000) (379624763/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-2579482651/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2493000787/10000000000) := imul_px (-2579482651/10000000000) (-2493000787/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (39031223/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (825230137/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-271212371/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (10956419/250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp115 rp116 h1 h2
  have hx10r : (3257467131057352717/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32605756209354819549/1024000000000000000) := imul_nn (3257467131057352717/102400000000000000) (32605756209354819549/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (414473/1048576) (446711/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (841/2048) (16119/1048576) (by norm_num) hx10
  have hc10r : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1846000669/2000000000) := cos_encl2 _ (841/2048) (isub (9106187671/10000000000) (1846000669/2000000000) (imul_nn (4583776927/5000000000) (4584318581/5000000000) pt78.1 hd10.1 (by norm_num)) (imul_px (-61366183/10000000000) (61366183/10000000000) pt78.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2066473203/5000000000) := sin_encl2 _ (841/2048) (iadd (120330909/312500000) (2066473203/5000000000) (imul_nn (498941489/1250000000) (1996001791/5000000000) pt78.2 hd10.1 (by norm_num)) (imul_px (-17617853/1250000000) (17617853/1250000000) pt78.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (9106187671/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (1846000669/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (120330909/312500000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2066473203/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2493654807/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1286721657/5000000000) := imul_nn (2493654807/10000000000) (1286721657/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (13180653/125000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (576159233/5000000000) := imul_nn (13180653/125000000) (576159233/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1344405461/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3398673451/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (783239869/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (795287613/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp117 rp118 h1 h2
  have hx11r : (16961512212132649399/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (67910792020947927423/2048000000000000000) := imul_nn (16961512212132649399/512000000000000000) (67910792020947927423/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (897593/524288) (914375/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3539/2048) (8391/524288) (by norm_num) hx11
  have hc11r : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-140756789/1000000000) := cos_encl2 _ (3539/2048) (isub (-1723911243/10000000000) (-140756789/1000000000) (imul_py (-782919919/5000000000) (-313127859/2000000000) pt81.1 hd11.1 (by norm_num)) (imul_px (-31614281/2000000000) (31614281/2000000000) pt81.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4950853529/5000000000) := sin_encl2 _ (3539/2048) (iadd (9850320961/10000000000) (4950853529/5000000000) (imul_nn (9875381543/10000000000) (2469161619/2500000000) pt81.2 hd11.1 (by norm_num)) (imul_nx (-12530291/5000000000) (12530291/5000000000) pt81.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1723911243/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-140756789/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9850320961/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4950853529/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-113974477/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-365330351/10000000000) := imul_px (-113974477/2500000000) (-365330351/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (511324711/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1309280727/5000000000) := imul_nn (511324711/2000000000) (1309280727/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1116456507/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (30333431/100000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (26092683/78125000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (105228417/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp119 rp120 h1 h2
  have hx12r : (35153974374537580261/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70375041228671238653/2048000000000000000) := imul_nn (35153974374537580261/1024000000000000000) (70375041228671238653/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3055679/1048576) (3090369/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3001/1024) (17345/1048576) (by norm_num) hx12
  have hc12r : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9742398839/10000000000) := cos_encl2 _ (3001/1024) (isub (-61331261/62500000) (-9742398839/10000000000) (imul_py (-9778369191/10000000000) (-611064463/625000000) pt84.1 hd12.1 (by norm_num)) (imul_px (-34632569/10000000000) (34632569/10000000000) pt84.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (563857179/2500000000) := sin_encl2 _ (3001/1024) (iadd (96582243/500000000) (563857179/2500000000) (imul_nn (2093393569/10000000000) (2093680007/10000000000) pt84.2 hd12.1 (by norm_num)) (imul_nx (-161748709/10000000000) (161748709/10000000000) pt84.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-61331261/62500000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9742398839/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (96582243/500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (563857179/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-123641353/500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2407832169/10000000000) := imul_px (-123641353/500000000) (-2407832169/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (477405689/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (284178343/5000000000) := imul_nn (477405689/10000000000) (284178343/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-119957023/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (625510931/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3817269113/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2388746683/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp121 rp122 h1 h2
  have hx13r : (36286338559995094053/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7264193075269348003/204800000000000000) := imul_nn (36286338559995094053/1024000000000000000) (7264193075269348003/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4214719/1048576) (4250689/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8267/2048) (17985/1048576) (by norm_num) hx13
  have hc13r : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6120223001/10000000000) := cos_encl2 _ (8267/2048) (isub (-1597197369/2500000000) (-6120223001/10000000000) (imul_py (-6254966269/10000000000) (-6107467/9765625) pt87.1 hd13.1 (by norm_num)) (imul_nx (-133823207/10000000000) (133823207/10000000000) pt87.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1538767383/2000000000) := sin_encl2 _ (8267/2048) (iadd (-7909552843/10000000000) (-1538767383/2000000000) (imul_py (-1950567177/2500000000) (-156022421/200000000) pt87.2 hd13.1 (by norm_num)) (imul_nx (-21456827/2000000000) (21456827/2000000000) pt87.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1597197369/2500000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-6120223001/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-7909552843/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1538767383/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-308005451/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-723009293/5000000000) := imul_px (-308005451/2000000000) (-723009293/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1906609539/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1817814673/10000000000) := imul_px (-1906609539/10000000000) (-1817814673/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1779941301/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-164101531/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (955329787/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2959678693/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp123 rp124 h1 h2
  have hx14r : (466684300525672313/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9342592829007380099/256000000000000000) := imul_nn (466684300525672313/12800000000000000) (9342592829007380099/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5288479/1048576) (5325281/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10365/2048) (18401/1048576) (by norm_num) hx14
  have hc14r : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (358118519/1000000000) := cos_encl2 _ (10365/2048) (isub (3250803751/10000000000) (358118519/1000000000) (imul_nn (3415731459/10000000000) (1708128741/5000000000) pt90.1 hd14.1 (by norm_num)) (imul_nx (-41231927/2500000000) (41231927/2500000000) pt90.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-373478529/400000000) := sin_encl2 _ (10365/2048) (iadd (-2364577789/2500000000) (-373478529/400000000) (imul_py (-587397547/625000000) (-9396913629/10000000000) pt90.2 hd14.1 (by norm_num)) (imul_px (-14987601/2500000000) (14987601/2500000000) pt90.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3250803751/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (358118519/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2364577789/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-373478529/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (368352381/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (414242079/5000000000) := imul_nn (368352381/5000000000) (414242079/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-437623889/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2115964483/10000000000) := imul_px (-437623889/2000000000) (-2115964483/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1043236539/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (7976503/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-277459871/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (84371421/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp125 rp126 h1 h2
  have hx15r : (38310786194979680837/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (299588631818128939/8000000000000000) := imul_nn (38310786194979680837/1024000000000000000) (299588631818128939/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3143965/524288) (3162851/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6159/1024) (9443/524288) (by norm_num) hx15
  have hc15r : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9689388493/10000000000) := cos_encl2 _ (6159/1024) (isub (959225019/1000000000) (9689388493/10000000000) (imul_nn (301251169/312500000) (385664051/400000000) pt93.1 hd15.1 (by norm_num)) (imul_nx (-23893609/5000000000) (23893609/5000000000) pt93.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1239562081/5000000000) := sin_encl2 _ (6159/1024) (iadd (-353358259/1250000000) (-1239562081/5000000000) (imul_py (-2653210293/10000000000) (-2652779941/10000000000) pt93.2 hd15.1 (by norm_num)) (imul_px (-173655779/10000000000) (173655779/10000000000) pt93.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (959225019/1000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9689388493/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-353358259/1250000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1239562081/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (522767903/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1078707229/5000000000) := imul_nn (522767903/2500000000) (1078707229/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-629422769/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-270219503/5000000000) := imul_px (-629422769/10000000000) (-270219503/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1047835073/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2165390961/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-11336033/125000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (75818801/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp127 rp128 h1 h2
  have hx16r : (19611906326756448887/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19630621300644546249/512000000000000000) := imul_nn (19611906326756448887/512000000000000000) (19630621300644546249/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (634511/1048576) (673137/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1277/2048) (19313/1048576) (by norm_num) hx16
  have hc16r : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4112869691/5000000000) := cos_encl2 _ (1277/2048) (isub (4004635069/5000000000) (4112869691/5000000000) (imul_nn (8116816267/10000000000) (8118193253/10000000000) pt96.1 hd16.1 (by norm_num)) (imul_px (-107546129/10000000000) (107546129/10000000000) pt96.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (5988610531/10000000000) := sin_encl2 _ (1277/2048) (iadd (2844286643/5000000000) (5988610531/10000000000) (imul_nn (5838096703/10000000000) (2919543557/5000000000) pt96.2 hd16.1 (by norm_num)) (imul_px (-149523417/10000000000) (149523417/10000000000) pt96.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (4004635069/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (4112869691/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (2844286643/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (5988610531/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1683740587/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (220889417/1250000000) := imul_nn (1683740587/10000000000) (220889417/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (47834979/400000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (643259227/5000000000) := imul_nn (47834979/400000000) (643259227/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (136578783/500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3932506297/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (57798367/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (794896829/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have e1 := imul_py (-1751194211/10000000000) (-1195064351/10000000000) hM hS16 (by norm_num)
  have e2 := imul_nn (499068297/1250000000) (10992320847/5000000000) hT hI16 (by norm_num)
  have e3 := icmul (1683740587/625000000) (220889417/78125000) (((16:ℕ)):ℝ) (by positivity) hr16 (by norm_num)
  have hPR : (29181201557/10000000000) ≤ PRe 16 σ t ∧ PRe 16 σ t ≤ (49063422719/10000000000) := iadd (29181201557/10000000000) (49063422719/10000000000) (iadd (448270433/2000000000) (20789577343/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (18868945733/5000000000) (6797638601/1250000000) hT hS16 (by norm_num)
  have f2 := imul_py (-707954989/10000000000) (-126433927/10000000000) hM hI16 (by norm_num)
  have f3 := icmul (47834979/25000000) (643259227/312500000) (((16:ℕ)):ℝ) (by positivity) hi16 (by norm_num)
  have hPI : (17280030129/10000000000) ≤ PIm 16 σ t ∧ PIm 16 σ t ≤ (35955072197/10000000000) := isub (17280030129/10000000000) (35955072197/10000000000) (isub (37864325393/10000000000) (55089063797/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-786918549/10000000000) (-368318253/5000000000) hM hr16 (by norm_num)
  have u2 := imul_nn (4130379931/2500000000) (889538309/500000000) hT hi16 (by norm_num)
  have hY := iadd (629384047/400000000) (8527064837/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (23261599691/10000000000) (4887350921/2000000000) hT hr16 (by norm_num)
  have v2 := imul_py (-2291611/40000000) (-261597541/5000000000) hM hi16 (by norm_num)
  have hYI := isub (23784794773/10000000000) (5001931471/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1914810335637/10000000000) (-955543866157/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (755531311/500000000) (8642883301/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-84592267741/2500000000) (-321777598021/10000000000) hw hr16 (by norm_num)
  have g2 := imul_nn (1807041219/10000000000) (2223845773/10000000000) hwi hi16 (by norm_num)
  have hZ := iadd (-67312405949/2000000000) (-39944219031/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (1272118733/5000000000) (1527297163/5000000000) hwi hr16 (by norm_num)
  have g4 := imul_py (-246343883271/10000000000) (-45708420771/2000000000) hw hi16 (by norm_num)
  have hZI := isub (231086341321/10000000000) (249398477597/10000000000) g3 g4 (by norm_num)
  have hPR2 : (18901209481/10000000000) ≤ PRe2 16 σ t ∧ PRe2 16 σ t ≤ (39531779673/10000000000) := PRe2_encl 16 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1195755229/2000000000) ≤ PIm2 16 σ t ∧ PIm2 16 σ t ≤ (198137697/78125000) := PIm2_encl 16 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18901209481/10000000000)^2 ≤ PRe2 16 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1195755229/2000000000)^2 ≤ PIm2 16 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 16 σ t (71/128) (9/16) (28321/2048) (225263/1048576) (18901209481/10000000000) (1195755229/2000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp16.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (28321/2048) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28321/2048) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp55 rp56 h1 h2
  have hx2r : (9815310650305917747/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (9815310650305917747/1024000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462463/1048576) (3472065/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1693/512) (4801/1048576) (by norm_num) hx2
  have hc2r : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232059843/1250000000) := cos_encl2 _ (1693/512) (isub (-9871627357/10000000000) (-1232059843/1250000000) (imul_py (-2466026187/2500000000) (-9864001353/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-7522609/10000000000) (7522609/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399453897/2500000000) := sin_encl2 _ (1693/512) (iadd (-1688160203/10000000000) (-399453897/2500000000) (imul_py (-1642996507/10000000000) (-410744821/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2822731/625000000) (2822731/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232059843/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-399453897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1689285563/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6710333819/10000000000) := imul_px (-1689285563/2500000000) (-6710333819/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-577773969/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1087799837/10000000000) := imul_px (-577773969/5000000000) (-1087799837/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (810714437/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3289666181/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-577773969/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1087799837/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp58 rp59 h1 h2
  have hx3r : (15556899313671574069/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (15556899313671574069/1024000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688367/262144) (692241/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5393/2048) (1937/262144) (by norm_num) hx3
  have hc3r : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2174892751/2500000000) := cos_encl2 _ (5393/2048) (isub (-8771732577/10000000000) (-2174892751/2500000000) (imul_py (-8735771031/10000000000) (-174710651/200000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-17980773/5000000000) (17980773/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (38526617/78125000) := sin_encl2 _ (5393/2048) (iadd (4802175689/10000000000) (38526617/78125000) (imul_nn (4866724901/10000000000) (1216714441/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-16137303/2500000000) (16137303/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2174892751/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (38526617/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-75158803/156250000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4729819167/10000000000) := imul_px (-75158803/156250000) (-4729819167/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2610866973/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (540848073/2000000000) := imul_nn (2610866973/10000000000) (540848073/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-391826411/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-720076493/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (291063807/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (101027533/625000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp61 rp62 h1 h2
  have hx4r : (19630621300625004759/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (19630621300625004759/1024000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (336491/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/512) (9621/1048576) (by norm_num) hx4
  have hc4r : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186238619/1250000000) := cos_encl2 _ (169/512) (isub (1886006667/2000000000) (1186238619/1250000000) (imul_nn (9459772039/10000000000) (1182521281/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1858669/625000000) (1858669/625000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831992319/2500000000) := sin_encl2 _ (169/512) (iadd (394279129/1250000000) (831992319/2500000000) (imul_nn (1620516469/5000000000) (324116937/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-43399953/5000000000) (43399953/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1186238619/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (831992319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4370770079/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (889284259/2000000000) := imul_nn (4370770079/10000000000) (889284259/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (1461970161/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (194911689/1250000000) := imul_nn (1461970161/10000000000) (194911689/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (560692887/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (3006268309/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (729322299/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (79393351/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp64 rp65 h1 h2
  have hx5r : (45580891118019722607/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (45580891118019722607/2048000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786111/524288) (1797377/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6999/2048) (5633/524288) (by norm_num) hx5
  have hc5r : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592014943/10000000000) := cos_encl2 _ (6999/2048) (isub (-4825552201/5000000000) (-9592014943/10000000000) (imul_py (-9621837349/10000000000) (-2405320499/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-29267053/10000000000) (29267053/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2620477697/10000000000) := sin_encl2 _ (6999/2048) (iadd (-282739079/1000000000) (-2620477697/10000000000) (imul_py (-340501607/1250000000) (-2723855631/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-51688967/5000000000) (51688967/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592014943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2620477697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-500308577/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3928256031/10000000000) := imul_px (-500308577/1250000000) (-3928256031/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1172564551/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-536587327/5000000000) := imul_px (-1172564551/10000000000) (-536587327/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1199004181/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-460993861/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (348944929/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1051279693/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp67 rp68 h1 h2
  have hx6r : (50744419927981293841/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (50744419927981293841/2048000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1553987/262144) (1560253/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12165/2048) (3133/262144) (by norm_num) hx6
  have hc6r : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728450451/5000000000) := cos_encl2 _ (12165/2048) (isub (9375784733/10000000000) (4728450451/5000000000) (imul_nn (4708003277/5000000000) (9416679081/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-40221821/10000000000) (40221821/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-406581507/1250000000) := sin_encl2 _ (12165/2048) (iadd (-1738989143/5000000000) (-406581507/1250000000) (imul_py (-3365435349/10000000000) (-3365194993/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-112542937/10000000000) (112542937/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4728450451/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-406581507/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3470377141/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1774874037/5000000000) := imul_nn (3470377141/10000000000) (1774874037/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-261099209/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-60197251/500000000) := imul_px (-261099209/2000000000) (-60197251/500000000) hp6 hs6 (by norm_num)
  have hS6 : (14196081/62500000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (82117511/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2196143/50000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (449307183/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp70 rp71 h1 h2
  have hx7r : (55110121331369067659/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (55110121331369067659/2048000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1862789/1048576) (1890171/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3665/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2042498379/10000000000) := cos_encl2 _ (3665/2048) (isub (-1148797613/5000000000) (-2042498379/10000000000) (imul_py (-1085069647/5000000000) (-2169954311/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-31863983/2500000000) (31863983/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (195800401/200000000) := sin_encl2 _ (3665/2048) (iadd (2433129503/2500000000) (195800401/200000000) (imul_nn (976085299/1000000000) (610105317/625000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-14167489/5000000000) (14167489/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2042498379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (195800401/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-12385991/156250000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-694058723/10000000000) := imul_px (-12385991/156250000) (-694058723/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3307194317/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3377697829/10000000000) := imul_nn (3307194317/10000000000) (3377697829/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (46208423/312500000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1933701629/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3746422917/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (855262439/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp73 rp74 h1 h2
  have hx8r : (58891863901888155221/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (58891863901888155221/2048000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3798955/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (931/256) (14421/1048576) (by norm_num) hx8
  have hc8r : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8732909819/10000000000) := cos_encl2 _ (931/256) (isub (-8864434097/10000000000) (-8732909819/10000000000) (imul_py (-8799088031/10000000000) (-1759651177/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-32673033/5000000000) (32673033/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185198537/400000000) := sin_encl2 _ (931/256) (iadd (-4872439391/10000000000) (-185198537/400000000) (imul_py (-1187856521/2500000000) (-1187744183/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-121013307/10000000000) (121013307/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8732909819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185198537/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-17768627/62500000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2755662661/10000000000) := imul_px (-17768627/62500000) (-2755662661/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-390669307/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-146098123/1000000000) := imul_px (-390669307/2500000000) (-146098123/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-5329339/39062500) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-102745129/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2183745689/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (563066193/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp76 rp77 h1 h2
  have hx9r : (15556899313678144541/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (15556899313678144541/512000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5506519/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10785/2048) (15401/1048576) (by norm_num) hx9
  have hc9r : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1345878657/2500000000) := cos_encl2 _ (10785/2048) (isub (5133091259/10000000000) (1345878657/2500000000) (imul_nn (2629009671/5000000000) (1051717309/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-124928083/10000000000) (124928083/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4213783281/5000000000) := sin_encl2 _ (10785/2048) (iadd (-2145738847/2500000000) (-4213783281/5000000000) (imul_py (-8505719697/10000000000) (-8504802253/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-77235691/10000000000) (77235691/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1345878657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4213783281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (151730321/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (323776067/2000000000) := imul_nn (151730321/1000000000) (323776067/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-516197267/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1245562679/5000000000) := imul_px (-516197267/2000000000) (-1245562679/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (76496213/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (796919303/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-198620323/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (324205607/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp79 rp80 h1 h2
  have hx10r : (6521151241865786831/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (6521151241865786831/204800000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13947/32768) (14949/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (903/2048) (501/32768) (by norm_num) hx10
  have hc10r : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108852977/10000000000) := cos_encl2 _ (903/2048) (isub (2244323913/2500000000) (9108852977/10000000000) (imul_nn (9042545799/10000000000) (904360283/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-65250147/10000000000) (65250147/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (440596861/1000000000) := sin_encl2 _ (903/2048) (iadd (12902903/31250000) (440596861/1000000000) (imul_nn (4267199377/10000000000) (4267698193/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-138270417/10000000000) (138270417/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9108852977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (440596861/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (625745623/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1292882067/5000000000) := imul_nn (625745623/2500000000) (1292882067/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1151197119/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (625369387/5000000000) := imul_nn (1151197119/10000000000) (625369387/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1327987459/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3382683437/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (753956473/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1574944381/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp82 rp83 h1 h2
  have hx11r : (33955396010448064157/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (33955396010448064157/1024000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1827977/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3603/2048) (16759/1048576) (by norm_num) hx11
  have hc11r : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-429108809/2500000000) := cos_encl2 _ (3603/2048) (isub (-2030666051/10000000000) (-429108809/2500000000) (imul_py (-1873670299/10000000000) (-468357747/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19624469/1250000000) (19624469/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2463211483/2500000000) := sin_encl2 _ (3603/2048) (iadd (305990593/312500000) (2463211483/2500000000) (imul_nn (306926411/312500000) (2455724939/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-467909/156250000) (467909/156250000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-429108809/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2463211483/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-273588029/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-113480081/2500000000) := imul_px (-273588029/5000000000) (-113480081/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2589466287/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (53098257/200000000) := imul_nn (2589466287/10000000000) (53098257/200000000) hp11 hs11 (by norm_num)
  have hS11 : (105439943/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2928763113/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (83585569/250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4229857231/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp85 rp86 h1 h2
  have hx12r : (70375041228619411223/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (70375041228619411223/2048000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1545015/524288) (1562313/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6069/2048) (8649/524288) (by norm_num) hx12
  have hc12r : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811036063/10000000000) := cos_encl2 _ (6069/2048) (isub (-987086309/1000000000) (-9811036063/10000000000) (imul_py (-9841619151/10000000000) (-4920140001/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-29243939/10000000000) (29243939/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1935072783/10000000000) := sin_encl2 _ (6069/2048) (iadd (161012391/1000000000) (1935072783/10000000000) (imul_nn (1772477739/10000000000) (886359477/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-162353829/10000000000) (162353829/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9811036063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1935072783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2476727/9765625) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2472328789/10000000000) := imul_px (-2476727/9765625) (-2472328789/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (202871321/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (497187581/10000000000) := imul_nn (202871321/5000000000) (497187581/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-106842397/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (114108581/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1874582701/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1181761203/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp88 rp89 h1 h2
  have hx13r : (72641930752641624279/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (72641930752641624279/2048000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2125339/524288) (2143205/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8337/2048) (8933/524288) (by norm_num) hx13
  have hc13r : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-584731499/1000000000) := cos_encl2 _ (8337/2048) (isub (-3060593913/5000000000) (-584731499/1000000000) (imul_py (-1196937151/2000000000) (-5983817061/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-136502071/10000000000) (136502071/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3954165393/5000000000) := sin_encl2 _ (8337/2048) (iadd (-4056715979/5000000000) (-3954165393/5000000000) (imul_py (-1602292563/2000000000) (-8010299929/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-101969143/10000000000) (101969143/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-584731499/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3954165393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-47043347/312500000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1409502277/10000000000) := imul_px (-47043347/312500000) (-1409502277/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-498835201/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-953156301/5000000000) := imul_px (-498835201/2500000000) (-953156301/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-483189173/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-953067953/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (876912299/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (282073221/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp91 rp92 h1 h2
  have hx14r : (934259282900089459/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2337874911873708653/64000000000000000) := imul_nn (934259282900089459/25600000000000000) (2337874911873708653/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2662635/524288) (2681109/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10437/2048) (9237/524288) (by norm_num) hx14
  have hc14r : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (244240857/625000000) := cos_encl2 _ (10437/2048) (isub (3580544299/10000000000) (244240857/625000000) (imul_nn (233994277/625000000) (3744489579/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-163364133/10000000000) (163364133/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9205065099/10000000000) := sin_encl2 _ (10437/2048) (iadd (-291826449/312500000) (-9205065099/10000000000) (imul_py (-9272475279/10000000000) (-2317759047/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-65971089/10000000000) (65971089/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (244240857/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9205065099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (103541853/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (230722401/2500000000) := imul_nn (103541853/1250000000) (230722401/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-34459273/156250000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1064764927/5000000000) := imul_px (-34459273/156250000) (-1064764927/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-276105467/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-30178349/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-225784437/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (172800589/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp94 rp95 h1 h2
  have hx15r : (76694689745389095991/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74968561621944133/2000000000000000) := imul_nn (76694689745389095991/2048000000000000000) (74968561621944133/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3162623/524288) (3181569/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12391/2048) (9473/524288) (by norm_num) hx15
  have hc15r : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442932427/2500000000) := cos_encl2 _ (12391/2048) (isub (9686740743/10000000000) (2442932427/2500000000) (imul_nn (9728441099/10000000000) (1216253669/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-10425089/2500000000) (10425089/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131745437/10000000000) := sin_encl2 _ (12391/2048) (iadd (-248373261/1000000000) (-2131745437/10000000000) (imul_py (-576981847/2500000000) (-2307550659/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-87902611/5000000000) (87902611/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2442932427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2131745437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2156822029/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2222270193/10000000000) := imul_nn (2156822029/10000000000) (2222270193/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-564846257/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-9492967/200000000) := imul_px (-564846257/10000000000) (-9492967/200000000) hp15 hs15 (by norm_num)
  have hS15 : (1052400161/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (548022961/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1016415131/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (108277003/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp97 rp98 h1 h2
  have hx16r : (39261242601263122141/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4912334068629917703/128000000000000000) := imul_nn (39261242601263122141/1024000000000000000) (4912334068629917703/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (336491/524288) (355733/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (169/256) (9621/524288) (by norm_num) hx16
  have hc16r : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8011497503/10000000000) := cos_encl2 _ (169/256) (isub (7785100977/10000000000) (8011497503/10000000000) (imul_nn (493602141/625000000) (30855329/39062500) pt42.1 hd16.1 (by norm_num)) (imul_px (-112533279/10000000000) (112533279/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6277353551/10000000000) := sin_encl2 _ (169/256) (iadd (5986419537/10000000000) (6277353551/10000000000) (imul_nn (153284257/250000000) (766550351/1250000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-144950743/10000000000) (144950743/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8011497503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6277353551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (209056469/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1758777309/10000000000) := imul_nn (209056469/1250000000) (1758777309/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1286045983/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1378077817/10000000000) := imul_nn (1286045983/10000000000) (1378077817/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2724851913/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3950869153/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (67407713/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1594631823/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp129 rp130 h1 h2
  have hx17r : (20059858779247367899/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20078982969332745657/512000000000000000) := imul_nn (20059858779247367899/512000000000000000) (20078982969332745657/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (776101/524288) (795739/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1535/1024) (9819/524288) (by norm_num) hx17
  have hc17r : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (903913231/10000000000) := cos_encl2 _ (1535/1024) (isub (106037337/2000000000) (903913231/10000000000) (imul_nn (179246769/2500000000) (17927821/250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-186800391/10000000000) (186800391/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987684591/10000000000) := sin_encl2 _ (1535/1024) (iadd (9959074819/10000000000) (9987684591/10000000000) (imul_nn (9972505093/10000000000) (9974254317/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-6715137/5000000000) (6715137/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (903913231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9987684591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (55066037/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (95983229/5000000000) := imul_nn (55066037/5000000000) (95983229/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2068730893/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2121111151/10000000000) := imul_nn (2068730893/10000000000) (2121111151/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2834983987/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4142835611/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (467672349/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1857871487/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1877222387/10000000000) (-631226903/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (32336300283/10000000000) (25716279743/5000000000) hT hI17 (by norm_num)
  have e3 := icmul (936122629/5000000000) (1631714893/5000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (16165661577/5000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (26716767733/5000000000) := iadd (16165661577/5000000000) (26716767733/5000000000) (iadd (3807384737/1250000000) (627126321/125000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (19601948607/5000000000) (28672144507/5000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-420924009/2500000000) (-520650857/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (35168425181/10000000000) (36058889567/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (4186309361/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (23859559869/10000000000) := isub (4186309361/10000000000) (23859559869/10000000000) (isub (2515324933/625000000) (1180559701/200000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-43492401/5000000000) (-49043189/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (14303839751/5000000000) (14679994851/5000000000) hT hi17 (by norm_num)
  have hY := iadd (285206947/100000000) (29310946513/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (1522973861/10000000000) (2657160719/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-961128491/10000000000) (-36849269/400000000) hM hi17 (by norm_num)
  have hYI := isub (1222102793/5000000000) (361828921/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1918466835023/10000000000) (-1914740755557/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (12964324951/10000000000) (15139465333/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-36828128311/10000000000) (-10543718529/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (2681969953/10000000000) (1605624437/5000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-17073079179/5000000000) (-2234523523/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (142778799/10000000000) (145313477/5000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-20346406983/500000000) (-39610833531/1000000000) hw hi17 (by norm_num)
  have hZI := isub (396251114109/10000000000) (203609383307/5000000000) g3 g4 (by norm_num)
  have hPR2 : (17508466767/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (39085559743/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2159786089/5000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (24633627501/10000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17508466767/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2159786089/5000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (35/64) (71/128) (7087/512) (1781511/8388608) (17508466767/10000000000) (2159786089/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (28321/2048) ≤ t) (h4 : t ≤ (7087/512)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28321/2048) ≤ t ∧ t ≤ (7087/512) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp99 rp100 h1 h2
  have hx2r : (9815310650305917747/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (2456167034317315279/256000000000000000) := imul_nn (9815310650305917747/1024000000000000000) (2456167034317315279/256000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3462463/1048576) (3472065/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1693/512) (4801/1048576) (by norm_num) hx2
  have hc2r : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1232059843/1250000000) := cos_encl2 _ (1693/512) (isub (-9871627357/10000000000) (-1232059843/1250000000) (imul_py (-2466026187/2500000000) (-9864001353/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-7522609/10000000000) (7522609/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-399453897/2500000000) := sin_encl2 _ (1693/512) (iadd (-1688160203/10000000000) (-399453897/2500000000) (imul_py (-1642996507/10000000000) (-410744821/2500000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-2822731/625000000) (2822731/625000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9871627357/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1232059843/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1688160203/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-399453897/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1680162501/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6674093793/10000000000) := imul_px (-1680162501/2500000000) (-6674093793/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-22986147/200000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1081925033/10000000000) := imul_px (-22986147/200000000) (-1081925033/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (819837499/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3325906207/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-22986147/200000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1081925033/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp101 rp102 h1 h2
  have hx3r : (15556899313671574069/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (7785865289797195913/512000000000000000) := imul_nn (15556899313671574069/1024000000000000000) (7785865289797195913/512000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (688367/262144) (692241/262144) hx3r (by norm_num)
  have hd3 := dtrig _ (5393/2048) (1937/262144) (by norm_num) hx3
  have hc3r : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2174892751/2500000000) := cos_encl2 _ (5393/2048) (isub (-8771732577/10000000000) (-2174892751/2500000000) (imul_py (-8735771031/10000000000) (-174710651/200000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-17980773/5000000000) (17980773/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (38526617/78125000) := sin_encl2 _ (5393/2048) (iadd (4802175689/10000000000) (38526617/78125000) (imul_nn (4866724901/10000000000) (1216714441/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-16137303/2500000000) (16137303/2500000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8771732577/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2174892751/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4802175689/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (38526617/78125000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-596131861/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2344698651/5000000000) := imul_px (-596131861/1250000000) (-2344698651/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1294277023/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2681129451/10000000000) := imul_nn (1294277023/5000000000) (2681129451/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-372426223/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-272698219/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (179905837/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (799602209/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp103 rp104 h1 h2
  have hx4r : (19630621300625004759/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (491233406863148393/25600000000000000) := imul_nn (19630621300625004759/1024000000000000000) (491233406863148393/25600000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (336491/1048576) (355733/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (169/512) (9621/1048576) (by norm_num) hx4
  have hc4r : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1186238619/1250000000) := cos_encl2 _ (169/512) (isub (1886006667/2000000000) (1186238619/1250000000) (imul_nn (9459772039/10000000000) (1182521281/1250000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-1858669/625000000) (1858669/625000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (831992319/2500000000) := sin_encl2 _ (169/512) (iadd (394279129/1250000000) (831992319/2500000000) (imul_nn (1620516469/5000000000) (324116937/1000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-43399953/5000000000) (43399953/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1886006667/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1186238619/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (394279129/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (831992319/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4323687969/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4398524937/10000000000) := imul_nn (4323687969/10000000000) (4398524937/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (4519443/31250000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (61699879/400000000) := imul_nn (4519443/31250000) (61699879/400000000) hp4 hs4 (by norm_num)
  have hS4 : (2833983077/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1517516921/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (360683557/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3141701393/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp105 rp106 h1 h2
  have hx5r : (45580891118019722607/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1140608648542677413/51200000000000000) := imul_nn (45580891118019722607/2048000000000000000) (1140608648542677413/51200000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1786111/524288) (1797377/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (6999/2048) (5633/524288) (by norm_num) hx5
  have hc5r : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9592014943/10000000000) := cos_encl2 _ (6999/2048) (isub (-4825552201/5000000000) (-9592014943/10000000000) (imul_py (-9621837349/10000000000) (-2405320499/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-29267053/10000000000) (29267053/10000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2620477697/10000000000) := sin_encl2 _ (6999/2048) (iadd (-282739079/1000000000) (-2620477697/10000000000) (imul_py (-340501607/1250000000) (-2723855631/10000000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-51688967/5000000000) (51688967/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4825552201/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9592014943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-282739079/1000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-2620477697/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-79049161/200000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-242448249/625000000) := imul_px (-79049161/200000000) (-242448249/625000000) hp5 hc5 (by norm_num)
  have hi5 : (-1157913439/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1059765203/10000000000) := imul_px (-1157913439/10000000000) (-1059765203/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1118474973/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-422069071/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1727555017/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (208193619/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp107 rp108 h1 h2
  have hx6r : (50744419927981293841/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (2539639871685106643/102400000000000000) := imul_nn (50744419927981293841/2048000000000000000) (2539639871685106643/102400000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (1553987/262144) (1560253/262144) hx6r (by norm_num)
  have hd6 := dtrig _ (12165/2048) (3133/262144) (by norm_num) hx6
  have hc6r : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4728450451/5000000000) := cos_encl2 _ (12165/2048) (isub (9375784733/10000000000) (4728450451/5000000000) (imul_nn (4708003277/5000000000) (9416679081/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-40221821/10000000000) (40221821/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-406581507/1250000000) := sin_encl2 _ (12165/2048) (iadd (-1738989143/5000000000) (-406581507/1250000000) (imul_py (-3365435349/10000000000) (-3365194993/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-112542937/10000000000) (112542937/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9375784733/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4728450451/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1738989143/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-406581507/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3422136927/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3500404509/10000000000) := imul_nn (3422136927/10000000000) (3500404509/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-128734889/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1187209501/10000000000) := imul_px (-128734889/1000000000) (-1187209501/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1151830977/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2656266367/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (440206127/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (894726689/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp109 rp110 h1 h2
  have hx7r : (55110121331369067659/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (3447666306590329437/128000000000000000) := imul_nn (55110121331369067659/2048000000000000000) (3447666306590329437/128000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1862789/1048576) (1890171/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3665/2048) (13691/1048576) (by norm_num) hx7
  have hc7r : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2042498379/10000000000) := cos_encl2 _ (3665/2048) (isub (-1148797613/5000000000) (-2042498379/10000000000) (imul_py (-1085069647/5000000000) (-2169954311/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-31863983/2500000000) (31863983/2500000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (195800401/200000000) := sin_encl2 _ (3665/2048) (iadd (2433129503/2500000000) (195800401/200000000) (imul_nn (976085299/1000000000) (610105317/625000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-14167489/5000000000) (14167489/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1148797613/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2042498379/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2433129503/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (195800401/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-390371769/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-341793587/5000000000) := imul_px (-390371769/5000000000) (-341793587/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3257297313/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (103960529/312500000) := imul_nn (3257297313/10000000000) (103960529/312500000) hp7 hs7 (by norm_num)
  have hS7 : (95182401/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1972679193/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (46218793/125000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4221463617/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp111 rp112 h1 h2
  have hx8r : (58891863901888155221/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (14737002205891312249/512000000000000000) := imul_nn (58891863901888155221/2048000000000000000) (14737002205891312249/512000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3798955/1048576) (3827797/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (931/256) (14421/1048576) (by norm_num) hx8
  have hc8r : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8732909819/10000000000) := cos_encl2 _ (931/256) (isub (-8864434097/10000000000) (-8732909819/10000000000) (imul_py (-8799088031/10000000000) (-1759651177/2000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-32673033/5000000000) (32673033/5000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-185198537/400000000) := sin_encl2 _ (931/256) (iadd (-4872439391/10000000000) (-185198537/400000000) (imul_py (-1187856521/2500000000) (-1187744183/2500000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-121013307/10000000000) (121013307/10000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8864434097/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8732909819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4872439391/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-185198537/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-699291921/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-271125693/1000000000) := imul_px (-699291921/2500000000) (-271125693/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1537495779/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-718719229/5000000000) := imul_px (-1537495779/10000000000) (-718719229/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-318562317/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-738577737/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2160007661/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2784025159/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp113 rp114 h1 h2
  have hx9r : (15556899313678144541/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (15571730579588105657/512000000000000000) := imul_nn (15556899313678144541/512000000000000000) (15571730579588105657/512000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5506519/1048576) (5537321/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10785/2048) (15401/1048576) (by norm_num) hx9
  have hc9r : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1345878657/2500000000) := cos_encl2 _ (10785/2048) (isub (5133091259/10000000000) (1345878657/2500000000) (imul_nn (2629009671/5000000000) (1051717309/2000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-124928083/10000000000) (124928083/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4213783281/5000000000) := sin_encl2 _ (10785/2048) (iadd (-2145738847/2500000000) (-4213783281/5000000000) (imul_py (-8505719697/10000000000) (-8504802253/10000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-77235691/10000000000) (77235691/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5133091259/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1345878657/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-2145738847/2500000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-4213783281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1491479599/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (795664041/5000000000) := imul_nn (1491479599/10000000000) (795664041/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1268529843/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-489745573/2000000000) := imul_px (-1268529843/5000000000) (-489745573/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (217230331/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (170550069/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-15082081/400000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (167648647/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp115 rp116 h1 h2
  have hx10r : (6521151241865786831/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (8159210277027562803/256000000000000000) := imul_nn (6521151241865786831/204800000000000000) (8159210277027562803/256000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (13947/32768) (14949/32768) hx10r (by norm_num)
  have hd10 := dtrig _ (903/2048) (501/32768) (by norm_num) hx10
  have hc10r : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9108852977/10000000000) := cos_encl2 _ (903/2048) (isub (2244323913/2500000000) (9108852977/10000000000) (imul_nn (9042545799/10000000000) (904360283/1000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-65250147/10000000000) (65250147/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (440596861/1000000000) := sin_encl2 _ (903/2048) (iadd (12902903/31250000) (440596861/1000000000) (imul_nn (4267199377/10000000000) (4267698193/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-138270417/10000000000) (138270417/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2244323913/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (9108852977/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (12902903/31250000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (440596861/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (491671757/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1269832519/5000000000) := imul_nn (491671757/2000000000) (1269832519/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1130673331/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1228440559/10000000000) := imul_nn (1130673331/10000000000) (1228440559/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (668897279/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3392415383/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (376810653/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1563737853/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp117 rp118 h1 h2
  have hx11r : (33955396010448064157/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (16993883798328376881/512000000000000000) := imul_nn (33955396010448064157/1024000000000000000) (16993883798328376881/512000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1827977/1048576) (1861495/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3603/2048) (16759/1048576) (by norm_num) hx11
  have hc11r : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-429108809/2500000000) := cos_encl2 _ (3603/2048) (isub (-2030666051/10000000000) (-429108809/2500000000) (imul_py (-1873670299/10000000000) (-468357747/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-19624469/1250000000) (19624469/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2463211483/2500000000) := sin_encl2 _ (3603/2048) (iadd (305990593/312500000) (2463211483/2500000000) (imul_nn (306926411/312500000) (2455724939/2500000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-467909/156250000) (467909/156250000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2030666051/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-429108809/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (305990593/312500000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2463211483/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-268510461/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-445496017/10000000000) := imul_px (-268510461/5000000000) (-445496017/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2541408381/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1302819929/5000000000) := imul_nn (2541408381/10000000000) (1302819929/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1069284097/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1473459683/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3295029687/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4169377711/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp119 rp120 h1 h2
  have hx12r : (70375041228619411223/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (17610533427053884691/512000000000000000) := imul_nn (70375041228619411223/2048000000000000000) (17610533427053884691/512000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1545015/524288) (1562313/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (6069/2048) (8649/524288) (by norm_num) hx12
  have hc12r : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9811036063/10000000000) := cos_encl2 _ (6069/2048) (isub (-987086309/1000000000) (-9811036063/10000000000) (imul_py (-9841619151/10000000000) (-4920140001/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-29243939/10000000000) (29243939/10000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1935072783/10000000000) := sin_encl2 _ (6069/2048) (iadd (161012391/1000000000) (1935072783/10000000000) (imul_nn (1772477739/10000000000) (886359477/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-162353829/10000000000) (162353829/10000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-987086309/1000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9811036063/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (161012391/1000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1935072783/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-155462989/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1212397923/5000000000) := imul_px (-155462989/625000000) (-1212397923/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (198970921/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (487628603/10000000000) := imul_nn (198970921/5000000000) (487628603/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-34883963/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (407909/7812500) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3692971529/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2328503157/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp121 rp122 h1 h2
  have hx13r : (72641930752641624279/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (1817779609633624141/51200000000000000) := imul_nn (72641930752641624279/2048000000000000000) (1817779609633624141/51200000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2125339/524288) (2143205/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8337/2048) (8933/524288) (by norm_num) hx13
  have hc13r : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-584731499/1000000000) := cos_encl2 _ (8337/2048) (isub (-3060593913/5000000000) (-584731499/1000000000) (imul_py (-1196937151/2000000000) (-5983817061/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-136502071/10000000000) (136502071/10000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3954165393/5000000000) := sin_encl2 _ (8337/2048) (iadd (-4056715979/5000000000) (-3954165393/5000000000) (imul_py (-1602292563/2000000000) (-8010299929/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-101969143/10000000000) (101969143/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-3060593913/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-584731499/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4056715979/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-3954165393/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-737760739/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-13815389/100000000) := imul_px (-737760739/5000000000) (-13815389/100000000) hp13 hc13 (by norm_num)
  have hi13 : (-244469363/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-116780807/625000000) := imul_px (-244469363/1250000000) (-116780807/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-456090277/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-42970769/500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (13897733/80000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1394256701/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp123 rp124 h1 h2
  have hx14r : (934259282900089459/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (2337874911873708653/64000000000000000) := imul_nn (934259282900089459/25600000000000000) (2337874911873708653/64000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2662635/524288) (2681109/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (10437/2048) (9237/524288) (by norm_num) hx14
  have hc14r : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (244240857/625000000) := cos_encl2 _ (10437/2048) (isub (3580544299/10000000000) (244240857/625000000) (imul_nn (233994277/625000000) (3744489579/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-163364133/10000000000) (163364133/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9205065099/10000000000) := sin_encl2 _ (10437/2048) (iadd (-291826449/312500000) (-9205065099/10000000000) (imul_py (-9272475279/10000000000) (-2317759047/2500000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-65971089/10000000000) (65971089/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3580544299/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (244240857/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-291826449/312500000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9205065099/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (405715669/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (904056819/10000000000) := imul_nn (405715669/5000000000) (904056819/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2160389497/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-104303671/500000000) := imul_px (-2160389497/10000000000) (-104303671/500000000) hp14 hs14 (by norm_num)
  have hS14 : (-101292977/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (44641439/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-52896609/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (351219991/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp125 rp126 h1 h2
  have hx15r : (76694689745389095991/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (74968561621944133/2000000000000000) := imul_nn (76694689745389095991/2048000000000000000) (74968561621944133/2000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3162623/524288) (3181569/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12391/2048) (9473/524288) (by norm_num) hx15
  have hc15r : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2442932427/2500000000) := cos_encl2 _ (12391/2048) (isub (9686740743/10000000000) (2442932427/2500000000) (imul_nn (9728441099/10000000000) (1216253669/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-10425089/2500000000) (10425089/2500000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2131745437/10000000000) := sin_encl2 _ (12391/2048) (iadd (-248373261/1000000000) (-2131745437/10000000000) (imul_py (-576981847/2500000000) (-2307550659/10000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-87902611/5000000000) (87902611/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9686740743/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2442932427/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-248373261/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2131745437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2111670169/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1087874171/5000000000) := imul_nn (2111670169/10000000000) (1087874171/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-11060431/200000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-464711853/10000000000) := imul_px (-11060431/200000000) (-464711853/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1098740399/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2220389781/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-488097211/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (237728129/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp127 rp128 h1 h2
  have hx16r : (39261242601263122141/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (4912334068629917703/128000000000000000) := imul_nn (39261242601263122141/1024000000000000000) (4912334068629917703/128000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (336491/524288) (355733/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (169/256) (9621/524288) (by norm_num) hx16
  have hc16r : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8011497503/10000000000) := cos_encl2 _ (169/256) (isub (7785100977/10000000000) (8011497503/10000000000) (imul_nn (493602141/625000000) (30855329/39062500) pt42.1 hd16.1 (by norm_num)) (imul_px (-112533279/10000000000) (112533279/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6277353551/10000000000) := sin_encl2 _ (169/256) (iadd (5986419537/10000000000) (6277353551/10000000000) (imul_nn (153284257/250000000) (766550351/1250000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-144950743/10000000000) (144950743/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7785100977/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (8011497503/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (5986419537/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6277353551/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (204576857/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1721090281/10000000000) := imul_nn (204576857/1250000000) (1721090281/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1258488897/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (674274203/5000000000) := imul_nn (1258488897/10000000000) (674274203/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (547071051/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1970740031/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (11291779/400000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (317255307/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp131 rp132 h1 h2
  have hx17r : (20059858779247367899/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (20078982969332745657/512000000000000000) := imul_nn (20059858779247367899/512000000000000000) (20078982969332745657/512000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (776101/524288) (795739/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (1535/1024) (9819/524288) (by norm_num) hx17
  have hc17r : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (903913231/10000000000) := cos_encl2 _ (1535/1024) (isub (106037337/2000000000) (903913231/10000000000) (imul_nn (179246769/2500000000) (17927821/250000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-186800391/10000000000) (186800391/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9987684591/10000000000) := sin_encl2 _ (1535/1024) (iadd (9959074819/10000000000) (9987684591/10000000000) (imul_nn (9972505093/10000000000) (9974254317/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-6715137/5000000000) (6715137/5000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (106037337/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (903913231/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9959074819/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9987684591/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (53860579/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (187764019/10000000000) := imul_nn (53860579/5000000000) (187764019/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2023444013/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (129667299/625000000) := imul_nn (2023444013/10000000000) (129667299/625000000) hp17 hs17 (by norm_num)
  have hS17 : (2843076413/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4129244081/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (288217311/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3660953319/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-367760801/2000000000) (-124384593/1000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (15942582939/5000000000) (50674172211/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (915629843/5000000000) (3191988323/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (31877621559/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (13155578651/2500000000) := iadd (31877621559/10000000000) (13155578651/2500000000) (iadd (30046361873/10000000000) (49430326281/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (9828951061/2500000000) (57156157817/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-65210731/400000000) (-252190147/2500000000) hM hI17 (by norm_num)
  have f3 := icmul (34398548221/10000000000) (2204344083/625000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (315941219/625000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (24387877871/10000000000) := isub (315941219/625000000) (24387877871/10000000000) (isub (1260142651/312500000) (14696606523/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-16722733/2000000000) (-23564003/5000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (1748839047/625000000) (14358627313/5000000000) hT hi17 (by norm_num)
  have hY := iadd (27897811087/10000000000) (1433506331/500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (372408559/2500000000) (649747853/2500000000) hT hr17 (by norm_num)
  have v2 := imul_py (-461939753/5000000000) (-177051351/2000000000) hM hi17 (by norm_num)
  have hYI := isub (2374890991/10000000000) (1761435459/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1918458290101/10000000000) (-382946442127/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (945315361/625000000) (8651123047/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-9005435971/2500000000) (-10312858549/5000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (765117083/2500000000) (3589656829/10000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-1030039861/312500000) (-17036060269/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (20366093/1250000000) (324873927/10000000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-79603617511/2000000000) (-38743534281/1000000000) hw hi17 (by norm_num)
  have hZI := isub (193799135777/5000000000) (199171480741/5000000000) g3 g4 (by norm_num)
  have hPR2 : (2172622921/1250000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (19294949481/5000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1298403893/2500000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (393017093/156250000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2172622921/1250000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1298403893/2500000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (71/128) (9/16) (7087/512) (1742511/8388608) (2172622921/1250000000) (1298403893/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (56723/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (56723/4096) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp134 rp135 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19658693761476093491/2048000000000000000) := imul_nn (2456167034310866109/256000000000000000) (19658693761476093491/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (434001/131072) (434607/131072) hx2r (by norm_num)
  have hd2 := dtrig _ (3393/1024) (303/131072) (by norm_num) hx2
  have hc2r : (-1232074607/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1231082837/1250000000) := cos_encl2 _ (3393/1024) (isub (-1232074607/1250000000) (-1231082837/1250000000) (imul_py (-492632147/500000000) (-2463154153/2500000000) pt133.1 hd2.1 (by norm_num)) (imul_nx (-988479/2500000000) (988479/2500000000) pt133.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1733164417/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-337521401/2000000000) := sin_encl2 _ (3393/1024) (iadd (-1733164417/10000000000) (-337521401/2000000000) (imul_py (-1710387997/10000000000) (-68415337/400000000) pt133.2 hd2.1 (by norm_num)) (imul_nx (-1138821/500000000) (1138821/500000000) pt133.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1232074607/1250000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1231082837/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1733164417/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-337521401/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-174241703/250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6926444713/10000000000) := imul_px (-174241703/250000000) (-6926444713/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-612766301/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-237374697/2000000000) := imul_px (-612766301/5000000000) (-237374697/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (75758297/250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3073555287/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-612766301/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-237374697/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp137 rp138 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62316584850171630277/4096000000000000000) := imul_nn (3892932644892145243/256000000000000000) (62316584850171630277/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (173041/65536) (173519/65536) hx3r (by norm_num)
  have hd3 := dtrig _ (5415/2048) (239/65536) (by norm_num) hx3
  have hc3r : (-55030951/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8770082801/10000000000) := cos_encl2 _ (5415/2048) (isub (-55030951/62500000) (-8770082801/10000000000) (imul_py (-8787546699/10000000000) (-4393744131/5000000000) pt136.1 hd3.1 (by norm_num)) (imul_px (-17405461/10000000000) (17405461/10000000000) pt136.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1185164717/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4804784347/10000000000) := sin_encl2 _ (5415/2048) (iadd (1185164717/2500000000) (4804784347/10000000000) (imul_nn (2386352869/5000000000) (4772737477/10000000000) pt136.2 hd3.1 (by norm_num)) (imul_nx (-3204687/1000000000) (3204687/1000000000) pt136.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-55030951/62500000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8770082801/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1185164717/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4804784347/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5083542983/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2510067891/5000000000) := imul_px (-5083542983/10000000000) (-2510067891/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (1356814511/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1387022173/5000000000) := imul_nn (1356814511/5000000000) (1387022173/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2053211103/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-389316099/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (74404821/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1587170861/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp140 rp141 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3931738752292700197/204800000000000000) := imul_nn (4912334068625027673/256000000000000000) (3931738752292700197/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355581/1048576) (365315/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (11/32) (4867/1048576) (by norm_num) hx4
  have hc4r : (1879846063/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (943061753/1000000000) := cos_encl2 _ (11/32) (isub (1879846063/2000000000) (943061753/1000000000) (imul_nn (9414873213/10000000000) (1176871829/1250000000) pt139.1 hd4.1 (by norm_num)) (imul_px (-7821449/5000000000) (7821449/5000000000) pt139.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3326464471/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1706950303/5000000000) := sin_encl2 _ (11/32) (iadd (3326464471/10000000000) (1706950303/5000000000) (imul_nn (1685082193/5000000000) (3370200691/10000000000) pt139.2 hd4.1 (by norm_num)) (imul_px (-8739983/2000000000) (8739983/2000000000) pt139.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1879846063/2000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (943061753/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3326464471/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1706950303/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (464898983/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (471530989/1000000000) := imul_nn (464898983/1000000000) (471530989/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (822657759/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (170695071/1000000000) := imul_nn (822657759/5000000000) (170695071/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (2595778727/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (553745879/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1566705969/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3294121571/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp143 rp144 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9129214670704993777/409600000000000000) := imul_nn (11406086485413854529/512000000000000000) (9129214670704993777/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (1797071/524288) (1802801/524288) hx5r (by norm_num)
  have hd5 := dtrig _ (7031/2048) (2865/524288) (by norm_num) hx5
  have hc5r : (-2398451769/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9562253641/10000000000) := cos_encl2 _ (7031/2048) (isub (-2398451769/2500000000) (-9562253641/10000000000) (imul_py (-9578101863/10000000000) (-4788979427/5000000000) pt142.1 hd5.1 (by norm_num)) (imul_nx (-15705213/10000000000) (15705213/10000000000) pt142.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1463177743/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1410816233/5000000000) := sin_encl2 _ (7031/2048) (iadd (-1463177743/5000000000) (-1410816233/5000000000) (imul_py (-359251929/1250000000) (-71849313/250000000) pt142.2 hd5.1 (by norm_num)) (imul_nx (-26170027/5000000000) (26170027/5000000000) pt142.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-2398451769/2500000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9562253641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1463177743/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1410816233/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2145241311/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-527866923/1250000000) := imul_px (-2145241311/5000000000) (-527866923/1250000000) hp5 hc5 (by norm_num)
  have hi5 : (-1308706467/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-311526237/2500000000) := imul_px (-1308706467/10000000000) (-311526237/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-338940779/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1454205989/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1824705471/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (2048016623/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp146 rp147 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20326794474614689447/819200000000000000) := imul_nn (12698199358412606527/512000000000000000) (20326794474614689447/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120357/524288) (3126555/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12201/2048) (3099/524288) (by norm_num) hx6
  have hc6r : (1891060509/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (593330657/625000000) := cos_encl2 _ (12201/2048) (isub (1891060509/2000000000) (593330657/625000000) (imul_nn (9474213773/10000000000) (2368594821/2500000000) pt145.1 hd6.1 (by norm_num)) (imul_nx (-4727807/2500000000) (4727807/2500000000) pt145.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1627699119/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-392917329/1250000000) := sin_encl2 _ (12201/2048) (iadd (-1627699119/5000000000) (-392917329/1250000000) (imul_py (-3199396381/10000000000) (-3199340489/10000000000) pt145.2 hd6.1 (by norm_num)) (imul_px (-56001857/10000000000) (56001857/10000000000) pt145.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1891060509/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (593330657/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1627699119/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-392917329/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1903225833/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (121113153/312500000) := imul_nn (1903225833/5000000000) (121113153/312500000) hp6 hc6 (by norm_num)
  have hi6 : (-664505601/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1265423979/10000000000) := imul_px (-664505601/5000000000) (-1265423979/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2111747771/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2421414907/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (495694269/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (195648161/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp149 rp150 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27594465346228764873/1024000000000000000) := imul_nn (13790665226348383973/512000000000000000) (27594465346228764873/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (944845/524288) (951603/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (463/256) (3379/524288) (by norm_num) hx7
  have hc7r : (-483652341/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2292941473/10000000000) := cos_encl2 _ (463/256) (isub (-483652341/2000000000) (-2292941473/10000000000) (imul_py (-2355626051/10000000000) (-2355577127/10000000000) pt148.1 hd7.1 (by norm_num)) (imul_px (-31317827/5000000000) (31317827/5000000000) pt148.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (388128323/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4866886807/5000000000) := sin_encl2 _ (463/256) (iadd (388128323/400000000) (4866886807/5000000000) (imul_nn (9718389923/10000000000) (4859295883/5000000000) pt148.2 hd7.1 (by norm_num)) (imul_nx (-1897731/1250000000) (1897731/1250000000) pt148.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-483652341/2000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2292941473/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (388128323/400000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4866886807/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-914017357/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-85357457/1000000000) := imul_px (-914017357/10000000000) (-85357457/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (3612133919/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (735804401/2000000000) := imul_nn (3612133919/10000000000) (735804401/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (598865207/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1567840337/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1026957047/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4461614649/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp152 rp153 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (117952162568755877621/4096000000000000000) := imul_nn (14737002205878371387/512000000000000000) (117952162568755877621/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1913795/524288) (1921085/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3745/1024) (3645/524288) (by norm_num) hx8
  have hc8r : (-136470063/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8665312223/10000000000) := cos_encl2 _ (3745/1024) (isub (-136470063/156250000) (-8665312223/10000000000) (imul_py (-8699803253/10000000000) (-4349796501/5000000000) pt151.1 hd8.1 (by norm_num)) (imul_nx (-34280779/10000000000) (34280779/10000000000) pt151.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-4991347883/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4870261679/10000000000) := sin_encl2 _ (3745/1024) (iadd (-4991347883/10000000000) (-4870261679/10000000000) (imul_py (-1232716091/2500000000) (-2465372599/5000000000) pt151.2 hd8.1 (by norm_num)) (imul_nx (-60483519/10000000000) (60483519/10000000000) pt151.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-136470063/156250000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8665312223/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-4991347883/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4870261679/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-48249473/156250000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-3014280203/10000000000) := imul_px (-48249473/156250000) (-3014280203/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-882354341/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-211768673/1250000000) := imul_px (-882354341/5000000000) (-211768673/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-945117929/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-723219933/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1171559753/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (553493053/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp155 rp156 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124633169700292947253/4096000000000000000) := imul_nn (3892932644893789427/128000000000000000) (124633169700292947253/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173519/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (5415/1024) (239/32768) (by norm_num) hx9
  have hc9r : (1076574013/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1101075183/2000000000) := cos_encl2 _ (5415/1024) (isub (1076574013/2000000000) (1101075183/2000000000) (imul_nn (680506323/1250000000) (1361048849/2500000000) pt154.1 hd9.1 (by norm_num)) (imul_nx (-61180519/10000000000) (61180519/10000000000) pt154.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8427839027/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8348199239/10000000000) := sin_encl2 _ (5415/1024) (iadd (-8427839027/10000000000) (-8348199239/10000000000) (imul_py (-2097032673/2500000000) (-4193953787/5000000000) pt154.2 hd9.1 (by norm_num)) (imul_px (-7941667/2000000000) (7941667/2000000000) pt154.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1076574013/2000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1101075183/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8427839027/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8348199239/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (220468957/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1835126181/10000000000) := imul_nn (220468957/1250000000) (1835126181/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-351160127/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2735371661/10000000000) := imul_px (-351160127/1250000000) (-2735371661/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-63242101/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (77737263/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-46616151/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (8023401/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp158 rp159 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65304767114975934087/2048000000000000000) := imul_nn (1631842055404217057/51200000000000000) (65304767114975934087/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (238857/524288) (247031/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (949/2048) (4087/524288) (by norm_num) hx10
  have hc10r : (8910358409/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (56126977/62500000) := cos_encl2 _ (949/2048) (isub (8910358409/10000000000) (56126977/62500000) (imul_nn (4472600733/5000000000) (8945473263/10000000000) pt157.1 hd10.1 (by norm_num)) (imul_px (-34843057/10000000000) (34843057/10000000000) pt157.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (879972737/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (907893079/2000000000) := sin_encl2 _ (949/2048) (iadd (879972737/2000000000) (907893079/2000000000) (imul_nn (1117399159/2500000000) (1117433111/2500000000) pt157.2 hd10.1 (by norm_num)) (imul_px (-69732951/10000000000) (69732951/10000000000) pt157.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8910358409/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (56126977/62500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (879972737/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (907893079/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2767466881/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (11093073/39062500) := imul_nn (2767466881/10000000000) (11093073/39062500) hp10 hc10 (by norm_num)
  have hi10 : (1366553001/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (358876417/2500000000) := imul_nn (1366553001/10000000000) (358876417/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (2640982679/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3228513003/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (900391491/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (183449909/1250000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp161 rp162 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136015813558992595149/4096000000000000000) := imul_nn (8496941899157707379/256000000000000000) (136015813558992595149/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861483/1048576) (1878165/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (913/512) (8341/1048576) (by norm_num) hx11
  have hc11r : (-2185890457/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2030307183/10000000000) := cos_encl2 _ (913/512) (isub (-2185890457/10000000000) (-2030307183/10000000000) (imul_py (-2108132169/10000000000) (-2108065471/10000000000) pt160.1 hd11.1 (by norm_num)) (imul_px (-4859893/625000000) (4859893/625000000) pt160.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2439546251/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9792032959/10000000000) := sin_encl2 _ (913/512) (iadd (2439546251/2500000000) (9792032959/10000000000) (imul_nn (9774954347/10000000000) (76369247/78125000) pt160.2 hd11.1 (by norm_num)) (imul_nx (-16769343/10000000000) (16769343/10000000000) pt160.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2185890457/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2030307183/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2439546251/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9792032959/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-329535519/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-600799091/10000000000) := imul_px (-329535519/5000000000) (-600799091/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2887596879/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1476205109/5000000000) := imul_nn (2887596879/10000000000) (1476205109/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1981911641/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (328464239/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (378798837/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (442000949/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp164 rp165 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (140951359895975377639/4096000000000000000) := imul_nn (17610533427040915481/512000000000000000) (140951359895975377639/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3124287/1048576) (3141569/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6119/2048) (8641/1048576) (by norm_num) hx12
  have hc12r : (-9894585501/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2467250359/2500000000) := cos_encl2 _ (6119/2048) (isub (-9894585501/10000000000) (-2467250359/2500000000) (imul_py (-4940980619/5000000000) (-9881625699/10000000000) pt163.1 hd12.1 (by norm_num)) (imul_px (-12624263/10000000000) (12624263/10000000000) pt163.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (725227169/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (403343727/2500000000) := sin_encl2 _ (6119/2048) (iadd (725227169/5000000000) (403343727/2500000000) (imul_nn (765944307/5000000000) (191492579/1250000000) pt163.2 hd12.1 (by norm_num)) (imul_nx (-20358569/2500000000) (20358569/2500000000) pt163.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9894585501/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2467250359/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (725227169/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (403343727/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-71408063/250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-279415969/1000000000) := imul_px (-71408063/250000000) (-279415969/1000000000) hp12 hc12 (by norm_num)
  have hi12 : (410659687/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (465741499/10000000000) := imul_nn (410659687/10000000000) (465741499/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-874410879/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-83222889/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (4198648057/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4885750989/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp167 rp168 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14549162240334141689/409600000000000000) := imul_nn (18177796096323265113/512000000000000000) (14549162240334141689/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (538025/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (8389/2048) (1129/131072) (by norm_num) hx13
  have hc13r : (-731207059/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-713606779/1250000000) := cos_encl2 _ (8389/2048) (isub (-731207059/1250000000) (-713606779/1250000000) (imul_py (-5779362551/10000000000) (-5779148153/10000000000) pt166.1 hd13.1 (by norm_num)) (imul_nx (-70293921/10000000000) (70293921/10000000000) pt166.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8210600147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4055367663/5000000000) := sin_encl2 _ (8389/2048) (iadd (-8210600147/10000000000) (-4055367663/5000000000) (imul_py (-2040204777/2500000000) (-1632103273/2000000000) pt166.2 hd13.1 (by norm_num)) (imul_nx (-49781039/10000000000) (49781039/10000000000) pt166.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-731207059/1250000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-713606779/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8210600147/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4055367663/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1622403667/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-775969007/5000000000) := imul_px (-1622403667/10000000000) (-775969007/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2277211979/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-440976699/2000000000) := imul_px (-2277211979/10000000000) (-440976699/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1248407273/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-107398987/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (960718039/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1340433747/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp170 rp171 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18711906113477123737/512000000000000000) := imul_nn (233787491187208573/6400000000000000) (18711906113477123737/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670219/131072) (672501/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (5245/1024) (1141/131072) (by norm_num) hx14
  have hc14r : (3903171887/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2031509103/5000000000) := cos_encl2 _ (5245/1024) (isub (3903171887/10000000000) (2031509103/5000000000) (imul_nn (796603917/2000000000) (995792627/2500000000) pt169.1 hd14.1 (by norm_num)) (imul_nx (-39923849/5000000000) (39923849/5000000000) pt169.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9207152057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1827491281/2000000000) := sin_encl2 _ (5245/1024) (iadd (-9207152057/10000000000) (-1827491281/2000000000) (imul_py (-9172478003/10000000000) (-9172130459/10000000000) pt169.2 hd14.1 (by norm_num)) (imul_px (-17337027/5000000000) (17337027/5000000000) pt169.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (3903171887/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2031509103/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9207152057/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1827491281/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (204375703/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1085887877/10000000000) := imul_nn (204375703/2000000000) (1085887877/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-123035811/500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1196125953/5000000000) := imul_px (-123035811/500000000) (-1196125953/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1474936031/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-126499183/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-269640071/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (72153897/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp173 rp174 h1 h2
  have hx15r : (19191951775204707577/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600034107645200657/16000000000000000) := imul_nn (19191951775204707577/512000000000000000) (600034107645200657/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (198839/32768) (199433/32768) hx15r (by norm_num)
  have hd15 := dtrig _ (6223/1024) (297/32768) (by norm_num) hx15
  have hc15r : (9769549027/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4903518309/5000000000) := cos_encl2 _ (6223/1024) (isub (9769549027/10000000000) (4903518309/5000000000) (imul_nn (2447022947/2500000000) (9788493857/10000000000) pt172.1 hd15.1 (by norm_num)) (imul_nx (-18542761/10000000000) (18542761/10000000000) pt172.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-426908453/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-48925447/250000000) := sin_encl2 _ (6223/1024) (iadd (-426908453/2000000000) (-48925447/250000000) (imul_py (-204582209/1000000000) (-409147611/2000000000) pt172.2 hd15.1 (by norm_num)) (imul_px (-3548807/400000000) (3548807/400000000) pt172.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9769549027/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4903518309/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-426908453/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-48925447/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1234839201/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1266083701/5000000000) := imul_nn (1234839201/5000000000) (1266083701/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-137784189/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-494721381/10000000000) := imul_px (-137784189/2500000000) (-494721381/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (994742371/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1899671487/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-545208449/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-206105793/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp176 rp177 h1 h2
  have hx16r : (9824668137253336627/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39317387522914466187/1024000000000000000) := imul_nn (9824668137253336627/256000000000000000) (39317387522914466187/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (355581/524288) (365315/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (11/16) (4867/524288) (by norm_num) hx16
  have hc16r : (7669105471/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1557452091/2000000000) := cos_encl2 _ (11/16) (isub (7669105471/10000000000) (1557452091/2000000000) (imul_nn (483001029/625000000) (3864174731/5000000000) pt175.1 hd16.1 (by norm_num)) (imul_px (-58910993/10000000000) (58910993/10000000000) pt175.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1254810917/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3208906789/5000000000) := sin_encl2 _ (11/16) (iadd (1254810917/2000000000) (3208906789/5000000000) (imul_nn (3172898681/5000000000) (6346070801/10000000000) pt175.2 hd16.1 (by norm_num)) (imul_px (-71742777/10000000000) (71742777/10000000000) pt175.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7669105471/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1557452091/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1254810917/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3208906789/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (234523981/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1946816043/10000000000) := imul_nn (234523981/1250000000) (1946816043/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (767451309/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (20055677/125000000) := imul_nn (767451309/5000000000) (20055677/125000000) hp16 hs16 (by norm_num)
  have hS16 : (2870934219/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (384648753/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (11112143/250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1398348367/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp179 rp180 h1 h2
  have hx17r : (5019745742329935253/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (160708360514951507253/4096000000000000000) := imul_nn (5019745742329935253/128000000000000000) (160708360514951507253/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1591083/1048576) (1610965/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3127/2048) (9941/1048576) (by norm_num) hx17
  have hc17r : (86133549/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (16686889/312500000) := cos_encl2 _ (3127/2048) (isub (86133549/2500000000) (16686889/312500000) (imul_nn (439247451/10000000000) (439267193/10000000000) pt178.1 hd17.1 (by norm_num)) (imul_px (-18942651/2000000000) (18942651/2000000000) pt178.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9985734131/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4997256011/5000000000) := sin_encl2 _ (3127/2048) (iadd (9985734131/10000000000) (4997256011/5000000000) (imul_nn (4994949297/5000000000) (9990347559/10000000000) pt178.2 hd17.1 (by norm_num)) (imul_px (-4164463/10000000000) (4164463/10000000000) pt178.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (86133549/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (16686889/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9985734131/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (4997256011/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (20433123/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (1618867/125000000) := imul_nn (20433123/2500000000) (1618867/125000000) hp17 hc17 (by norm_num)
  have hi17 : (2368876453/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2424026669/10000000000) := imul_nn (2368876453/10000000000) (2424026669/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2952666711/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (397599689/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2813362173/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (955593759/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-397599689/2000000000) (-726632823/5000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (19470993867/5000000000) (52933735149/10000000000) hT hI17 (by norm_num)
  have e3 := icmul (347363091/2500000000) (27520739/125000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (38343441653/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (53682128623/10000000000) := iadd (38343441653/10000000000) (53682128623/10000000000) (iadd (36953989289/10000000000) (51480469503/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (40870212853/10000000000) (55061150291/10000000000) hT hS17 (by norm_num)
  have f2 := imul_py (-955593759/5000000000) (-692350847/5000000000) hM hI17 (by norm_num)
  have f3 := icmul (40270899701/10000000000) (41208453373/10000000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (523230587/5000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (4175359527/2500000000) := isub (523230587/5000000000) (4175359527/2500000000) (isub (42254914547/10000000000) (56972337809/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-1618867/250000000) (-4022771/1000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (8197376671/2500000000) (4196107933/1250000000) hT hi17 (by norm_num)
  have hY := iadd (8181188001/2500000000) (16764317877/5000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (141415569/1250000000) (896747977/5000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-242402667/2000000000) (-1165931379/10000000000) hM hi17 (by norm_num)
  have hYI := isub (2297255931/10000000000) (3005509289/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-960158875287/5000000000) (-1918414344787/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (216381073/1000000000) hT h2s (by norm_num)
  have g1 := imul_py (-777184759/312500000) (-3919919627/2500000000) hw hr17 (by norm_num)
  have g2 := imul_nn (0) (131128373/2500000000) hwi hi17 (by norm_num)
  have hZ := iadd (-777184759/312500000) (-1894395627/1250000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (224187/80000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-93098028807/2000000000) (-227224328423/5000000000) hw hi17 (by norm_num)
  have hZI := isub (227224328423/5000000000) (46551816741/1000000000) g3 g4 (by norm_num)
  have hPR2 : (21457212441/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (37245462597/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1771396023/10000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (3566952389/2000000000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (21457212441/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1771396023/10000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (1/2) (65/128) (56723/4096) (4069075/16777216) (21457212441/10000000000) (1771396023/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (56723/4096) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56723/4096) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp134 rp135 h1 h2
  have hx2r : (19658693761424475561/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (19658693761424475561/2048000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3476433/1048576) (3481647/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6795/2048) (2607/1048576) (by norm_num) hx2
  have hc2r : (-4924695749/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9840641023/10000000000) := cos_encl2 _ (6795/2048) (isub (-4924695749/5000000000) (-9840641023/10000000000) (imul_py (-393801259/400000000) (-4922500523/5000000000) pt181.1 hd2.1 (by norm_num)) (imul_nx (-4360023/10000000000) (4360023/10000000000) pt181.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1778146093/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-345837333/2000000000) := sin_encl2 _ (6795/2048) (iadd (-1778146093/10000000000) (-345837333/2000000000) (imul_py (-175366909/1000000000) (-438415917/2500000000) pt181.2 hd2.1 (by norm_num)) (imul_nx (-24477003/10000000000) (24477003/10000000000) pt181.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-4924695749/5000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9840641023/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1778146093/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-345837333/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6964573161/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-216275099/312500000) := imul_px (-6964573161/10000000000) (-216275099/312500000) hp2 hc2 (by norm_num)
  have hi2 : (-1257339457/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-608057977/5000000000) := imul_px (-1257339457/10000000000) (-608057977/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3035426839/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (96224901/312500000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1257339457/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-608057977/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp137 rp138 h1 h2
  have hx3r : (31158292425034168847/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (31158292425034168847/2048000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2776249/1048576) (2784071/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2715/1024) (3911/1048576) (by norm_num) hx3
  have hc3r : (-8839828181/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4402322487/5000000000) := cos_encl2 _ (2715/1024) (isub (-8839828181/10000000000) (-4402322487/5000000000) (imul_py (-8822267261/10000000000) (-4411102947/5000000000) pt182.1 hd3.1 (by norm_num)) (imul_px (-439023/250000000) (439023/250000000) pt182.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4675309901/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (1185288399/2500000000) := sin_encl2 _ (2715/1024) (iadd (4675309901/10000000000) (1185288399/2500000000) (imul_nn (4708215373/10000000000) (1177062031/2500000000) pt182.2 hd3.1 (by norm_num)) (imul_nx (-128537/39062500) (128537/39062500) pt182.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839828181/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4402322487/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4675309901/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (1185288399/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5103678669/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5039919723/10000000000) := imul_px (-5103678669/10000000000) (-5039919723/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2676222227/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (85540847/312500000) := imul_nn (2676222227/10000000000) (85540847/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-206825183/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1960722891/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (141888277/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (30423823/200000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp140 rp141 h1 h2
  have hx4r : (39317387522875327317/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (39317387522875327317/2048000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (91327/262144) (93761/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (723/2048) (1217/262144) (by norm_num) hx4
  have hc4r : (187343027/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9399354339/10000000000) := cos_encl2 _ (723/2048) (isub (187343027/200000000) (9399354339/10000000000) (imul_nn (1876640457/2000000000) (2345825851/2500000000) pt183.1 hd4.1 (by norm_num)) (imul_px (-3210187/2000000000) (3210187/2000000000) pt183.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3413801239/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3500962221/10000000000) := sin_encl2 _ (723/2048) (iadd (3413801239/10000000000) (3500962221/10000000000) (imul_nn (34573631/100000000) (86435009/250000000) pt183.2 hd4.1 (by norm_num)) (imul_px (-43561861/10000000000) (43561861/10000000000) pt183.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (187343027/200000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9399354339/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3413801239/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3500962221/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (579140391/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (469967829/1000000000) := imul_nn (579140391/1250000000) (469967829/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (211064187/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (218810191/1250000000) := imul_nn (211064187/1250000000) (218810191/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (1282435649/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2738955399/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1553698133/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1635836339/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp143 rp144 h1 h2
  have hx5r : (91292146706946531741/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (91292146706946531741/4096000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3605545/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7053/2048) (5591/1048576) (by norm_num) hx5
  have hc5r : (-9562548563/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9530668967/10000000000) := cos_encl2 _ (7053/2048) (isub (-9562548563/10000000000) (-9530668967/10000000000) (imul_py (-9546676619/10000000000) (-9546540911/10000000000) pt184.1 hd5.1 (by norm_num)) (imul_nx (-1983993/1250000000) (1983993/1250000000) pt184.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756910053/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-731448067/2500000000) := sin_encl2 _ (7053/2048) (iadd (-756910053/2500000000) (-731448067/2500000000) (imul_py (-1488368699/5000000000) (-1488347541/5000000000) pt184.2 hd5.1 (by norm_num)) (imul_nx (-25451407/5000000000) (25451407/5000000000) pt184.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9562548563/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9530668967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756910053/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-731448067/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-534562923/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2104493393/5000000000) := imul_px (-534562923/1250000000) (-2104493393/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1354002391/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1292104577/10000000000) := imul_px (-1354002391/10000000000) (-1292104577/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-855816043/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1470031387/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (14027151/80000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1979568101/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp146 rp147 h1 h2
  have hx6r : (101633972372969984483/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (101633972372969984483/4096000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3126453/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12225/2048) (3147/524288) (by norm_num) hx6
  have hc6r : (4746256531/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4764878603/5000000000) := cos_encl2 _ (12225/2048) (isub (4746256531/5000000000) (4764878603/5000000000) (imul_nn (9511049463/10000000000) (1902244161/2000000000) pt185.1 hd6.1 (by norm_num)) (imul_nx (-18536401/10000000000) (18536401/10000000000) pt185.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3145241759/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-757751331/2500000000) := sin_encl2 _ (12225/2048) (iadd (-3145241759/10000000000) (-757751331/2500000000) (imul_py (-1544075679/5000000000) (-123523829/400000000) pt185.2 hd6.1 (by norm_num)) (imul_px (-57090401/10000000000) (57090401/10000000000) pt185.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4746256531/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4764878603/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3145241759/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-757751331/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (477678953/1250000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1945254183/5000000000) := imul_nn (477678953/1250000000) (1945254183/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1284039993/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1220201597/10000000000) := imul_px (-1284039993/10000000000) (-1220201597/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1054899769/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2420476979/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (234676941/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (94920813/1250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp149 rp150 h1 h2
  have hx7r : (110377861384811540017/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (110377861384811540017/4096000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1902921/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (1865/1024) (6839/1048576) (by norm_num) hx7
  have hc7r : (-2541999711/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-483114901/2000000000) := cos_encl2 _ (1865/1024) (isub (-2541999711/10000000000) (-483114901/2000000000) (imul_py (-247881347/1000000000) (-1239380373/5000000000) pt186.1 hd7.1 (by norm_num)) (imul_px (-63186241/10000000000) (63186241/10000000000) pt186.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (604470667/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9704071259/10000000000) := sin_encl2 _ (1865/1024) (iadd (604470667/625000000) (9704071259/10000000000) (imul_nn (9687697937/10000000000) (4843951997/5000000000) pt186.2 hd7.1 (by norm_num)) (imul_nx (-3233453/2000000000) (3233453/2000000000) pt186.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2541999711/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-483114901/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (604470667/625000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9704071259/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-192157189/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-449613083/5000000000) := imul_px (-192157189/2000000000) (-449613083/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3600341631/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1833897783/5000000000) := imul_nn (3600341631/10000000000) (1833897783/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1149013593/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1521250813/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (4069695513/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (442716207/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp152 rp153 h1 h2
  have hx8r : (117952162568652301423/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (117952162568652301423/4096000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3841889/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3759/1024) (7327/1048576) (by norm_num) hx8
  have hc8r : (-8666860763/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-537255297/625000000) := cos_encl2 _ (3759/1024) (isub (-8666860763/10000000000) (-537255297/625000000) (imul_py (-215789453/250000000) (-1726273479/2000000000) pt187.1 hd8.1 (by norm_num)) (imul_nx (-35282643/10000000000) (35282643/10000000000) pt187.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5109656221/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2494452703/5000000000) := sin_encl2 _ (3759/1024) (iadd (-5109656221/10000000000) (-2494452703/5000000000) (imul_py (-5049342449/10000000000) (-2524609589/5000000000) pt187.2 hd8.1 (by norm_num)) (imul_nx (-15078443/2500000000) (15078443/2500000000) pt187.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8666860763/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-537255297/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5109656221/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2494452703/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-191512453/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2990199017/10000000000) := imul_px (-191512453/625000000) (-2990199017/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1806537013/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1735420307/10000000000) := imul_px (-1806537013/10000000000) (-1735420307/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-383037131/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-367237051/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (4526317/20000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2691741763/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp155 rp156 h1 h2
  have hx9r : (31158292425047328583/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (31158292425047328583/1024000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5552499/1048576) (5568141/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (2715/512) (7821/1048576) (by norm_num) hx9
  have hc9r : (1376090539/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5628442849/10000000000) := cos_encl2 _ (2715/512) (isub (1376090539/2500000000) (5628442849/10000000000) (imul_nn (5566325083/10000000000) (2783239961/5000000000) pt188.1 hd9.1 (by norm_num)) (imul_nx (-61962927/10000000000) (61962927/10000000000) pt188.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4174501643/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8265734941/10000000000) := sin_encl2 _ (2715/512) (iadd (-4174501643/5000000000) (-8265734941/10000000000) (imul_py (-1661496931/2000000000) (-2076813393/2500000000) pt188.2 hd9.1 (by norm_num)) (imul_px (-41518631/10000000000) (41518631/10000000000) pt188.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1376090539/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5628442849/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4174501643/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8265734941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (360711953/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1876148511/10000000000) := imul_nn (360711953/2000000000) (1876148511/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2783002423/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2708351403/10000000000) := imul_px (-2783002423/10000000000) (-2708351403/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-11162589/1000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (407200307/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-519843923/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-415241/250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp158 rp159 h1 h2
  have hx10r : (13060953422984817853/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (13060953422984817853/409600000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (493543/1048576) (509977/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (245/512) (8217/1048576) (by norm_num) hx10
  have hc10r : (8840438053/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8912877369/10000000000) := cos_encl2 _ (245/512) (isub (8840438053/10000000000) (8912877369/10000000000) (imul_nn (8876521433/10000000000) (8876793989/10000000000) pt189.1 hd10.1 (by norm_num)) (imul_px (-1804169/500000000) (1804169/500000000) pt189.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (566864671/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (292136371/625000000) := sin_encl2 _ (245/512) (iadd (566864671/1250000000) (292136371/625000000) (imul_nn (4604478961/10000000000) (4604620343/10000000000) pt189.2 hd10.1 (by norm_num)) (imul_px (-69561593/10000000000) (69561593/10000000000) pt189.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8840438053/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8912877369/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (566864671/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (292136371/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (343218791/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2818500609/10000000000) := imul_nn (343218791/1250000000) (2818500609/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (176062413/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1478106799/10000000000) := imul_nn (176062413/1250000000) (1478106799/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1317062219/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (806425229/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (888655381/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1461497159/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp161 rp162 h1 h2
  have hx11r : (68007906779444424391/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (68007906779444424391/2048000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1877773/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (921/512) (8435/1048576) (by norm_num) hx11
  have hc11r : (-1169483573/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2182173937/10000000000) := cos_encl2 _ (921/512) (isub (-1169483573/5000000000) (-2182173937/10000000000) (imul_py (-2260607113/10000000000) (-226053397/1000000000) pt190.1 hd11.1 (by norm_num)) (imul_px (-78360033/10000000000) (78360033/10000000000) pt190.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4861316049/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9759317019/10000000000) := sin_encl2 _ (921/512) (iadd (4861316049/5000000000) (9759317019/10000000000) (imul_nn (9740816971/10000000000) (4870566073/5000000000) pt190.2 hd11.1 (by norm_num)) (imul_nx (-18184873/10000000000) (18184873/10000000000) pt190.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1169483573/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2182173937/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4861316049/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9759317019/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-141045083/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-645738797/10000000000) := imul_px (-141045083/2000000000) (-645738797/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (719269057/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2942545987/10000000000) := imul_nn (719269057/2500000000) (2942545987/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1928899023/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2579962119/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3765731609/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2202021573/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp164 rp165 h1 h2
  have hx12r : (140951359895871574549/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (140951359895871574549/4096000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3141557/1048576) (3159115/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6153/2048) (8779/1048576) (by norm_num) hx12
  have hc12r : (-4958740781/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2473558271/2500000000) := cos_encl2 _ (6153/2048) (isub (-4958740781/5000000000) (-2473558271/2500000000) (imul_py (-2476507729/2500000000) (-990568373/1000000000) pt191.1 hd12.1 (by norm_num)) (imul_px (-5725323/5000000000) (5725323/5000000000) pt191.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (642348399/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (362654349/2500000000) := sin_encl2 _ (6153/2048) (iadd (642348399/5000000000) (362654349/2500000000) (imul_nn (1367633129/10000000000) (273536213/2000000000) pt191.2 hd12.1 (by norm_num)) (imul_nx (-82936331/10000000000) (82936331/10000000000) pt191.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-4958740781/5000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2473558271/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (642348399/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (362654349/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2862932047/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2801303397/10000000000) := imul_px (-2862932047/10000000000) (-2801303397/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (181864803/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (26172339/625000000) := imul_nn (181864803/5000000000) (26172339/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-7297133/78125000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-110670639/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (825892243/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (482280057/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp167 rp168 h1 h2
  have hx13r : (145491622403237557077/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (145491622403237557077/4096000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4303547/1048576) (4321605/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8423/2048) (9029/1048576) (by norm_num) hx13
  have hc13r : (-2857088517/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-557179379/1000000000) := cos_encl2 _ (8423/2048) (isub (-2857088517/5000000000) (-557179379/1000000000) (imul_py (-2821545007/5000000000) (-564288081/1000000000) pt192.1 hd13.1 (by norm_num)) (imul_nx (-3554351/500000000) (3554351/500000000) pt192.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1660845533/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-820673941/1000000000) := sin_encl2 _ (8423/2048) (iadd (-1660845533/2000000000) (-820673941/1000000000) (imul_py (-4127818283/5000000000) (-8255330509/10000000000) pt192.2 hd13.1 (by norm_num)) (imul_nx (-48591099/10000000000) (48591099/10000000000) pt192.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2857088517/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-557179379/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1660845533/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-820673941/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-396207103/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1514678469/10000000000) := imul_px (-396207103/2500000000) (-1514678469/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1151589797/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-223098197/1000000000) := imul_px (-1151589797/5000000000) (-223098197/1000000000) hp13 hs13 (by norm_num)
  have hS13 : (-629715359/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1736019747/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1826281621/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (12959093/50000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp170 rp171 h1 h2
  have hx14r : (1871190611346413417/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (74883251727858313/2048000000000000) := imul_nn (1871190611346413417/51200000000000000) (74883251727858313/2048000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5379993/1048576) (5398631/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (5263/1024) (9319/1048576) (by norm_num) hx14
  have hc14r : (126960453/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2112332733/5000000000) := cos_encl2 _ (5263/1024) (isub (126960453/312500000) (2112332733/5000000000) (imul_nn (4143618157/10000000000) (828756361/2000000000) pt193.1 hd14.1 (by norm_num)) (imul_nx (-80883661/10000000000) (80883661/10000000000) pt193.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9137874867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9063861457/10000000000) := sin_encl2 _ (5263/1024) (iadd (-9137874867/10000000000) (-9063861457/10000000000) (imul_py (-142203873/156250000) (-2275172113/2500000000) pt193.2 hd14.1 (by norm_num)) (imul_px (-7365399/2000000000) (7365399/2000000000) pt193.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (126960453/312500000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2112332733/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9137874867/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-9063861457/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (265913289/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (282272487/2500000000) := imul_nn (265913289/2500000000) (282272487/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-1221100551/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2372984219/10000000000) := imul_px (-1221100551/5000000000) (-2372984219/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-36380207/250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-606929799/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-615919481/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (218834381/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp173 rp174 h1 h2
  have hx15r : (153608731557067394933/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2401278889259393/64000000000000) := imul_nn (153608731557067394933/4096000000000000000) (2401278889259393/64000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6381845/1048576) (6400747/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12483/2048) (9451/1048576) (by norm_num) hx15
  have hc15r : (306456673/312500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9840697601/10000000000) := cos_encl2 _ (12483/2048) (isub (306456673/312500000) (9840697601/10000000000) (imul_nn (2455864013/2500000000) (1964771017/2000000000) pt194.1 hd15.1 (by norm_num)) (imul_nx (-4210629/2500000000) (4210629/2500000000) pt194.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-978599537/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-17800349/100000000) := sin_encl2 _ (12483/2048) (iadd (-978599537/5000000000) (-17800349/100000000) (imul_py (-1868654939/10000000000) (-373715807/2000000000) pt194.2 hd15.1 (by norm_num)) (imul_px (-17708827/2000000000) (17708827/2000000000) pt194.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (306456673/312500000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9840697601/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-978599537/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-17800349/100000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2479048069/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (635214659/2500000000) := imul_nn (2479048069/10000000000) (635214659/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-101069383/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-112495309/2500000000) := imul_px (-101069383/2000000000) (-112495309/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (1023839789/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1933928837/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-280316599/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-46229371/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp176 rp177 h1 h2
  have hx16r : (78634775045776917383/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (157344409987158363/4096000000000000) := imul_nn (78634775045776917383/2048000000000000000) (157344409987158363/4096000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (91327/131072) (93761/131072) hx16r (by norm_num)
  have hd16 := dtrig _ (723/1024) (1217/131072) (by norm_num) hx16
  have hc16r : (7548704233/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7669520869/10000000000) := cos_encl2 _ (723/1024) (isub (7548704233/10000000000) (7669520869/10000000000) (imul_nn (152178971/200000000) (951159569/1250000000) pt195.1 hd16.1 (by norm_num)) (imul_px (-60244317/10000000000) (60244317/10000000000) pt195.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (3208717849/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6559019241/10000000000) := sin_encl2 _ (723/1024) (iadd (3208717849/5000000000) (6559019241/10000000000) (imul_nn (6488087627/10000000000) (405522957/625000000) pt195.2 hd16.1 (by norm_num)) (imul_px (-70651929/10000000000) (70651929/10000000000) pt195.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (7548704233/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (7669520869/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (3208717849/5000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6559019241/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (369347309/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (479345283/2500000000) := imul_nn (369347309/2000000000) (479345283/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (784989891/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1639755593/10000000000) := imul_nn (784989891/5000000000) (1639755593/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1435288167/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3851309969/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (224356693/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (704304369/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp179 rp180 h1 h2
  have hx17r : (40177090128711855137/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (643139429100964197/16384000000000000) := imul_nn (40177090128711855137/1024000000000000000) (643139429100964197/16384000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (201369/131072) (203879/131072) hx17r (by norm_num)
  have hd17 := dtrig _ (1583/1024) (1255/131072) (by norm_num) hx17
  have hc17r : (153222531/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (86168099/2500000000) := cos_encl2 _ (1583/1024) (isub (153222531/10000000000) (86168099/2500000000) (imul_nn (248941757/10000000000) (24895317/1000000000) pt196.1 hd17.1 (by norm_num)) (imul_px (-47859613/5000000000) (47859613/5000000000) pt196.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (2498514671/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (624955271/625000000) := sin_encl2 _ (1583/1024) (iadd (2498514671/2500000000) (624955271/625000000) (imul_nn (624777649/625000000) (2499225159/2500000000) pt196.2 hd17.1 (by norm_num)) (imul_px (-23837/100000000) (23837/100000000) pt196.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (153222531/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (86168099/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (2498514671/2500000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (624955271/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (18174189/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (16719077/2000000000) := imul_nn (18174189/5000000000) (16719077/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1185425627/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1212592063/5000000000) := imul_nn (1185425627/5000000000) (1212592063/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (363365589/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1967452677/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (17622279/62500000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (119806027/312500000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp198 rp199 h1 h2
  have hx18r : (20493819652886348869/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (32805719452131631/819200000000000) := imul_nn (20493819652886348869/512000000000000000) (32805719452131631/819200000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1220471/524288) (1230473/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (4787/2048) (5001/524288) (by norm_num) hx18
  have hc18r : (-1401130107/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6867927027/10000000000) := cos_encl2 _ (4787/2048) (isub (-1401130107/2000000000) (-6867927027/10000000000) (imul_py (-6936946573/10000000000) (-6936630989/10000000000) pt197.1 hd18.1 (by norm_num)) (imul_px (-34351981/5000000000) (34351981/5000000000) pt197.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7136195233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1817215281/2500000000) := sin_encl2 _ (4787/2048) (iadd (7136195233/10000000000) (1817215281/2500000000) (imul_nn (3601182171/5000000000) (1440538403/2000000000) pt197.2 hd18.1 (by norm_num)) (imul_nx (-66169109/10000000000) (66169109/10000000000) pt197.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1401130107/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-6867927027/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7136195233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (1817215281/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1651248613/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-791320371/5000000000) := imul_px (-1651248613/10000000000) (-791320371/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1644460297/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (85664399/500000000) := imul_nn (1644460297/10000000000) (85664399/500000000) hp18 hs18 (by norm_num)
  have hS18 : (1255676099/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (588066153/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4464024937/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1386770211/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-588066153/5000000000) (-618028079/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (3863722023/625000000) (76854696753/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-14861237517/5000000000) (-7121883339/2500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (7730236257/2500000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (23874567659/5000000000) := iadd (7730236257/2500000000) (23874567659/5000000000) (iadd (30321710031/5000000000) (38118334337/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (2173636333/1250000000) (32590580257/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-1386770211/5000000000) (-2197137273/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (14800142673/5000000000) (770979591/250000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-11252955703/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (5763835333/10000000000) := isub (-11252955703/10000000000) (5763835333/10000000000) (isub (19586227937/10000000000) (35364120679/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (77895599/1000000000) (825624307/10000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (5693281337/2500000000) (23737571501/10000000000) hT hi18 (by norm_num)
  have hY := iadd (11776040669/5000000000) (767599869/312500000) u1 u2 (by norm_num)
  have v1 := imul_px (-22878017283/10000000000) (-21917024123/10000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-85664399/1000000000) (-404691401/5000000000) hM hi18 (by norm_num)
  have hYI := isub (-22068634481/10000000000) (-21060380133/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-384428780079/2000000000) (-1920239625573/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2164840699/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (303904946583/10000000000) (39674218119/1250000000) hw hr18 (by norm_num)
  have g2 := imul_nn (0) (74179911/2000000000) hwi hi18 (by norm_num)
  have hZ := iadd (303904946583/10000000000) (317764644507/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-357469021/10000000000) (0) hwi hr18 (by norm_num)
  have g4 := imul_py (-164659302019/5000000000) (-157887891249/5000000000) hw hi18 (by norm_num)
  have hZI := isub (315418313477/10000000000) (164659302019/5000000000) g3 g4 (by norm_num)
  have hPR2 : (20046314469/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (37444227263/10000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (184376083/2500000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (18322775741/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (20046314469/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (184376083/2500000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (1/2) (65/128) (28375/2048) (1977215/8388608) (20046314469/10000000000) (184376083/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp201 rp202 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt200.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt200.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt200.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt200.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-277280983/400000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6883100709/10000000000) := imul_px (-277280983/400000000) (-6883100709/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-626186919/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-295204673/2500000000) := imul_px (-626186919/5000000000) (-295204673/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (122719017/400000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3116899291/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-626186919/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-295204673/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp204 rp205 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt203.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt203.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt203.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt203.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5059596413/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-622031793/1250000000) := imul_px (-5059596413/10000000000) (-622031793/1250000000) hp3 hc3 (by norm_num)
  have hi3 : (331802151/1250000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (550438759/2000000000) := imul_nn (331802151/1250000000) (550438759/2000000000) hp3 hs3 (by norm_num)
  have hS3 : (-497905247/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1859355053/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (140204337/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1571375103/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp207 rp208 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt206.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt206.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt206.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt206.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (114586371/250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2332623/5000000) := imul_nn (114586371/250000000) (2332623/5000000) hp4 hc4 (by norm_num)
  have hi4 : (1625980891/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (432758121/2500000000) := imul_nn (1625980891/10000000000) (432758121/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (647958463/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2805890947/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3028024261/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3302407587/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp210 rp211 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt209.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt209.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt209.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt209.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-847377357/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-831279001/2000000000) := imul_px (-847377357/2000000000) (-831279001/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-668570101/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1231088657/10000000000) := imul_px (-668570101/5000000000) (-1231088657/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1645052933/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-675252029/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1690884059/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (207131893/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp213 rp214 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt212.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt212.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt212.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt212.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3753421327/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1918314071/5000000000) := imul_nn (3753421327/10000000000) (1918314071/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-655476551/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-18800613/156250000) := imul_px (-655476551/5000000000) (-18800613/156250000) hp6 hs6 (by norm_num)
  have hS6 : (1054184197/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (621531021/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (379930957/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (434039849/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp216 rp217 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt215.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt215.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt215.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt215.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-189269243/2000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-840419509/10000000000) := imul_px (-189269243/2000000000) (-840419509/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3546021337/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (181190271/500000000) := imul_nn (3546021337/10000000000) (181190271/500000000) hp7 hs7 (by norm_num)
  have hS7 : (1162022179/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (65828183/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1962976147/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2245942559/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp219 rp220 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt218.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt218.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt218.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt218.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3038480811/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-735503339/2500000000) := imul_px (-3038480811/10000000000) (-735503339/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-355509969/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-208342839/1250000000) := imul_px (-355509969/2000000000) (-208342839/1250000000) hp8 hs8 (by norm_num)
  have hS8 : (-234557329/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1296308781/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2148402449/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1412571203/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp222 rp223 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt221.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt221.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt221.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt221.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1733732579/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (921957051/5000000000) := imul_nn (1733732579/10000000000) (921957051/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2761688913/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2662555353/10000000000) := imul_px (-2761688913/10000000000) (-2662555353/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-142726053/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (547605321/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-9582601/156250000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (162587053/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp225 rp226 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt224.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt224.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt224.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt224.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2696732973/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2788885139/10000000000) := imul_nn (2696732973/10000000000) (2788885139/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (134328839/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (290400209/2000000000) := imul_nn (134328839/1000000000) (290400209/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (63850173/250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (166824523/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (365000963/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (807294049/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp228 rp229 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt227.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt227.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt227.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt227.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-692198303/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-147348061/2500000000) := imul_px (-692198303/10000000000) (-147348061/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2823680013/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (90560677/312500000) := imul_nn (2823680013/10000000000) (90560677/312500000) hp11 hs11 (by norm_num)
  have hS11 : (1861808617/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (343387277/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3553681939/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2256264881/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp231 rp232 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt230.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt230.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt230.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt230.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-280808871/1000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1370239567/5000000000) := imul_px (-280808871/1000000000) (-1370239567/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (357346627/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (228288259/5000000000) := imul_nn (357346627/10000000000) (228288259/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-946280093/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (3309541/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1955514283/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (124227657/250000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp234 rp235 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (18177796096323265113/512000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (540201/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4203/1024) (2217/131072) (by norm_num) hx13
  have hc13r : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348235267/625000000) := cos_encl2 _ (4203/1024) (isub (-1170052963/2000000000) (-348235267/625000000) (imul_py (-713927881/1250000000) (-5710606039/10000000000) pt233.1 hd13.1 (by norm_num)) (imul_nx (-138841767/10000000000) (138841767/10000000000) pt233.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8110731309/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8305115741/10000000000) (-8110731309/10000000000) (imul_py (-8208510631/10000000000) (-8207336419/10000000000) pt233.2 hd13.1 (by norm_num)) (imul_nx (-9660511/1000000000) (9660511/1000000000) pt233.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-348235267/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8110731309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-795190939/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-742310217/5000000000) := imul_px (-795190939/5000000000) (-742310217/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-225772781/1000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1080569533/5000000000) := imul_px (-225772781/1000000000) (-1080569533/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2536661971/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-184750169/1250000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (413325189/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1403983607/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp237 rp238 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (74883251727858313/2048000000000000) := imul_nn (233787491187208573/6400000000000000) (74883251727858313/2048000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670219/131072) (674805/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (2293/131072) (by norm_num) hx14
  have hc14r : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4223479657/10000000000) := cos_encl2 _ (2627/512) (isub (487895591/1250000000) (4223479657/10000000000) (imul_nn (1015752819/2500000000) (4063633109/10000000000) pt236.1 hd14.1 (by norm_num)) (imul_nx (-39961637/2500000000) (39961637/2500000000) pt236.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-566539227/625000000) := sin_encl2 _ (2627/512) (iadd (-9208205863/10000000000) (-566539227/625000000) (imul_py (-1827423169/2000000000) (-182714353/200000000) pt236.2 hd14.1 (by norm_num)) (imul_px (-35545009/5000000000) (35545009/5000000000) pt236.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4223479657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-566539227/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (200204763/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (34554333/312500000) := imul_nn (200204763/2000000000) (34554333/312500000) hp14 hc14 (by norm_num)
  have hi14 : (-2410777369/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-464951329/2000000000) := imul_px (-2410777369/10000000000) (-464951329/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-383909539/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-46532837/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-757476613/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (483210569/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp240 rp241 h1 h2
  have hx15r : (19191951775204707577/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2401278889259393/64000000000000) := imul_nn (19191951775204707577/512000000000000000) (2401278889259393/64000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6363127/1048576) (6401033/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (18953/1048576) (by norm_num) hx15
  have hc15r : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2460596843/2500000000) := cos_encl2 _ (12465/2048) (isub (9770114897/10000000000) (2460596843/2500000000) (imul_nn (980545013/1000000000) (9807052139/10000000000) pt239.1 hd15.1 (by norm_num)) (imul_nx (-35335233/10000000000) (35335233/10000000000) pt239.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-222167803/1250000000) := sin_encl2 _ (12465/2048) (iadd (-2132186493/10000000000) (-222167803/1250000000) (imul_py (-195492413/1000000000) (-1954604787/10000000000) pt239.2 hd15.1 (by norm_num)) (imul_px (-177262363/10000000000) (177262363/10000000000) pt239.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2460596843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-222167803/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (604529359/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (622023599/2500000000) := imul_nn (604529359/2500000000) (622023599/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-539003503/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-109973699/2500000000) := imul_px (-539003503/10000000000) (-109973699/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (11030991/125000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (21158317/100000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-324120029/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (43315773/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp243 rp244 h1 h2
  have hx16r : (9824668137253336627/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (157344409987158363/4096000000000000) := imul_nn (9824668137253336627/256000000000000000) (157344409987158363/4096000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (177863/262144) (187449/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1427/2048) (4793/262144) (by norm_num) hx16
  have hc16r : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311459181/400000000) := cos_encl2 _ (1427/2048) (isub (3775262333/5000000000) (311459181/400000000) (imul_nn (1916965287/2500000000) (7669143043/10000000000) pt242.1 hd16.1 (by norm_num)) (imul_px (-58668241/5000000000) (58668241/5000000000) pt242.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6557716643/10000000000) := sin_encl2 _ (1427/2048) (iadd (6276201131/10000000000) (6557716643/10000000000) (imul_nn (3208211273/5000000000) (1604373807/2500000000) pt242.2 hd16.1 (by norm_num)) (imul_px (-28044283/2000000000) (28044283/2000000000) pt242.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (311459181/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6557716643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (72304031/400000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1904908893/10000000000) := imul_nn (72304031/400000000) (1904908893/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (11738491/78125000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (401075117/2500000000) := imul_nn (11738491/78125000) (401075117/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (538016011/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4020740593/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (51511683/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1647616241/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp246 rp247 h1 h2
  have hx17r : (5019745742329935253/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (643139429100964197/16384000000000000) := imul_nn (5019745742329935253/128000000000000000) (643139429100964197/16384000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (397739/262144) (407637/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1573/1024) (4949/262144) (by norm_num) hx17
  have hc17r : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (53524169/1000000000) := cos_encl2 _ (1573/1024) (isub (15782801/1000000000) (53524169/1000000000) (imul_nn (346503969/10000000000) (346565731/10000000000) pt245.1 hd17.1 (by norm_num)) (imul_px (-188675959/10000000000) (188675959/10000000000) pt245.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000535599/10000000000) := sin_encl2 _ (1573/1024) (iadd (9985669011/10000000000) (10000535599/10000000000) (imul_nn (2498052951/2500000000) (4996996403/5000000000) pt245.2 hd17.1 (by norm_num)) (imul_px (-6542793/10000000000) (6542793/10000000000) pt245.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (53524169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (10000535599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (228883/62500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (63486721/5000000000) := imul_nn (228883/62500000) (63486721/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (1158501547/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2372390729/10000000000) := imul_nn (1158501547/5000000000) (2372390729/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (545340267/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (829542807/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1261524913/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (402000697/1000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp249 rp250 h1 h2
  have hx18r : (2560508081025431561/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (32805719452131631/819200000000000) := imul_nn (2560508081025431561/64000000000000000) (32805719452131631/819200000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (151311/65536) (153841/65536) hx18r (by norm_num)
  have hd18 := dtrig _ (149/64) (1265/65536) (by norm_num) hx18
  have hc18r : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53826257/80000000) := cos_encl2 _ (149/64) (isub (-7010092399/10000000000) (-53826257/80000000) (imul_py (-1373965431/2000000000) (-6868547369/10000000000) pt248.1 hd18.1 (by norm_num)) (imul_px (-35066311/2500000000) (35066311/2500000000) pt248.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (14798683/20000000) := sin_encl2 _ (149/64) (iadd (7132779907/10000000000) (14798683/20000000) (imul_nn (45408649/62500000) (7266737567/10000000000) pt248.2 hd18.1 (by norm_num)) (imul_nx (-132603933/10000000000) (132603933/10000000000) pt248.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-53826257/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (14798683/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-161540333/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-757921177/5000000000) := imul_px (-161540333/1000000000) (-757921177/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1606973323/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (852550881/5000000000) := imul_nn (1606973323/10000000000) (852550881/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (222259601/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2631871681/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4130023149/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1431277183/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp252 rp253 h1 h2
  have hx19r : (20867239045345891413/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (83548456033873159/2048000000000000) := imul_nn (20867239045345891413/512000000000000000) (83548456033873159/2048000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3205717/1048576) (3246507/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (6301/2048) (20395/1048576) (by norm_num) hx19
  have hc19r : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2491104519/2500000000) := cos_encl2 _ (6301/2048) (isub (-1951474/1953125) (-2491104519/2500000000) (imul_py (-498946313/500000000) (-1247129837/1250000000) pt251.1 hd19.1 (by norm_num)) (imul_px (-631031/500000000) (631031/500000000) pt251.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (33718431/400000000) := sin_encl2 _ (6301/2048) (iadd (454654059/10000000000) (33718431/400000000) (imul_nn (10136657/156250000) (324434393/5000000000) pt251.2 hd19.1 (by norm_num)) (imul_nx (-194091989/10000000000) (194091989/10000000000) pt251.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2491104519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (33718431/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-280011551/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-436640797/2000000000) := imul_px (-280011551/1250000000) (-436640797/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (99614703/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (4724769/250000000) := imul_nn (99614703/10000000000) (4724769/250000000) hp19 hs19 (by norm_num)
  have hS19 : (-1128794403/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (28041731/625000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1057409463/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1478524873/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp255 rp256 h1 h2
  have hx20r : (21230754622670458263/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (680031226096959349/16384000000000000) := imul_nn (21230754622670458263/512000000000000000) (680031226096959349/16384000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (3950197/1048576) (3991947/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (1939/512) (20875/1048576) (by norm_num) hx20
  have hc20r : (-4053829281/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3933269347/5000000000) := cos_encl2 _ (1939/512) (isub (-4053829281/5000000000) (-3933269347/5000000000) (imul_py (-3993945041/5000000000) (-3993153587/5000000000) pt254.1 hd20.1 (by norm_num)) (imul_nx (-748553/62500000) (748553/62500000) pt254.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-617513523/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2927949/5000000) := sin_encl2 _ (1939/512) (iadd (-617513523/1000000000) (-2927949/5000000) (imul_py (-3008056351/5000000000) (-375932533/625000000) pt254.2 hd20.1 (by norm_num)) (imul_nx (-2484727/156250000) (2484727/156250000) pt254.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4053829281/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3933269347/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-617513523/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2927949/5000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-44274787/250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-41964281/250000000) := imul_px (-44274787/250000000) (-41964281/250000000) hp20 hc20 (by norm_num)
  have hi20 : (-1348861919/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1249538373/10000000000) := imul_px (-1348861919/10000000000) (-1249538373/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2899785883/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-153737943/1250000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2880775933/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (4664561119/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp258 rp259 h1 h2
  have hx21r : (21576530516139222847/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (4319416208521379/102400000000000) := imul_nn (21576530516139222847/512000000000000000) (4319416208521379/102400000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4657889/1048576) (4700447/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9139/2048) (21279/1048576) (by norm_num) hx21
  have hc21r : (-667633617/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2276776361/10000000000) := cos_encl2 _ (9139/2048) (isub (-667633617/2500000000) (-2276776361/10000000000) (imul_py (-1236955057/5000000000) (-494680143/2000000000) pt257.1 hd21.1 (by norm_num)) (imul_nx (-98312177/5000000000) (98312177/5000000000) pt257.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-243484023/250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818479281/5000000000) := sin_encl2 _ (9139/2048) (iadd (-243484023/250000000) (-4818479281/5000000000) (imul_py (-4844578639/5000000000) (-2421790551/2500000000) pt257.2 hd21.1 (by norm_num)) (imul_nx (-25101821/5000000000) (25101821/5000000000) pt257.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-667633617/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2276776361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-243484023/250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4818479281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-569061173/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-47375161/1000000000) := imul_px (-569061173/10000000000) (-47375161/1000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1037674707/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2005258277/10000000000) := imul_px (-1037674707/5000000000) (-2005258277/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-216802941/625000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-851827577/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (805426519/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1329651421/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp261 rp262 h1 h2
  have hx22r : (21906217866943702451/512000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (701666636912541351/16384000000000000) := imul_nn (21906217866943702451/512000000000000000) (701666636912541351/16384000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5333545/1048576) (5376471/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (10459/2048) (21463/1048576) (by norm_num) hx22
  have hc22r : (3654111697/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1008209911/2500000000) := cos_encl2 _ (10459/2048) (isub (3654111697/10000000000) (1008209911/2500000000) (imul_nn (1921536527/5000000000) (3843878287/10000000000) pt260.1 hd22.1 (by norm_num)) (imul_nx (-188961357/10000000000) (188961357/10000000000) pt260.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-931039629/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1830220783/2000000000) := sin_encl2 _ (10459/2048) (iadd (-931039629/1000000000) (-1830220783/2000000000) (imul_py (-2307929263/2500000000) (-9229783153/10000000000) pt260.2 hd22.1 (by norm_num)) (imul_px (-39339619/5000000000) (39339619/5000000000) pt260.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3654111697/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1008209911/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-931039629/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1830220783/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (742326163/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (839290503/10000000000) := imul_nn (742326163/10000000000) (839290503/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-968812037/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-929515081/5000000000) := imul_px (-968812037/5000000000) (-929515081/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-2726520893/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-864364651/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-226439511/2000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (20006817/250000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3331031/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3413641/16777216) := rpow_mid 23 (by norm_num) rp264 rp265 h1 h2
  have hx23r : (11110623754141597961/256000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (711757187016120669/16384000000000000) := imul_nn (11110623754141597961/256000000000000000) (711757187016120669/16384000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (2989363/524288) (3011277/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (1465/256) (10957/524288) (by norm_num) hx23
  have hc23r : (1671356943/2000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8580844951/10000000000) := cos_encl2 _ (1465/256) (isub (1671356943/2000000000) (8580844951/10000000000) (imul_nn (423394501/500000000) (4234869823/5000000000) pt263.1 hd23.1 (by norm_num)) (imul_nx (-22221061/2000000000) (22221061/2000000000) pt263.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-686668907/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2569087579/5000000000) := sin_encl2 _ (1465/256) (iadd (-686668907/1250000000) (-2569087579/5000000000) (imul_py (-53163437/100000000) (-2657591357/5000000000) pt263.2 hd23.1 (by norm_num)) (imul_px (-44251889/2500000000) (44251889/2500000000) pt263.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1671356943/2000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (8580844951/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-686668907/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2569087579/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (414799287/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (872967367/5000000000) := imul_nn (414799287/2500000000) (872967367/5000000000) hp23 hc23 (by norm_num)
  have hi23 : (-558862957/5000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-1020158573/10000000000) := imul_px (-558862957/5000000000) (-1020158573/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-213464749/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (881570083/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2249923469/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-219885893/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (407341/2097152) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (208791/1048576) := rpow_mid 24 (by norm_num) rp267 rp268 h1 h2
  have hx24r : (22522867495669196087/512000000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (721418219489187361/16384000000000000) := imul_nn (22522867495669196087/512000000000000000) (721418219489187361/16384000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (4023/524288) (26185/524288) hx24r (by norm_num)
  have hd24 := dtrig _ (59/2048) (11081/524288) (by norm_num) hx24
  have hc24r : (2496882519/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (5000969281/5000000000) := cos_encl2 _ (59/2048) (isub (2496882519/2500000000) (5000969281/5000000000) (imul_nn (4996809013/5000000000) (2498962653/2500000000) pt266.1 hd24.1 (by norm_num)) (imul_px (-121759/200000000) (121759/200000000) pt266.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (1534323/200000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (99862339/2000000000) := sin_encl2 _ (59/2048) (iadd (1534323/200000000) (99862339/2000000000) (imul_nn (143990877/5000000000) (288046091/10000000000) pt266.2 hd24.1 (by norm_num)) (imul_px (-52816401/2500000000) (52816401/2500000000) pt266.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (2496882519/2500000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (5000969281/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (1534323/200000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (99862339/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (484982787/2500000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (995786073/5000000000) := imul_nn (484982787/2500000000) (995786073/5000000000) hp24 hc24 (by norm_num)
  have hi24 : (7450493/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (99422253/10000000000) := imul_nn (7450493/5000000000) (99422253/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (872607403/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (2873142229/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-2235022483/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-3011591/250000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1414124691/10000000000) (-42266921/1000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-619323857/200000000) (-333486647/2000000000) hT hI24 (by norm_num)
  have e3 := icmul (1454948361/312500000) (2987358219/625000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (14178030011/10000000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (45707629059/10000000000) := iadd (14178030011/10000000000) (45707629059/10000000000) (iadd (-32380317541/10000000000) (-418020489/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (12078454423/10000000000) (39807329467/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (2333983/400000000) (1100050129/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (22351479/625000000) (298266759/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (4296135111/5000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (9847839057/2500000000) := isub (4296135111/5000000000) (9847839057/2500000000) (isub (5489202147/5000000000) (9937244973/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-245056729/2500000000) (-939654149/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (206256421/10000000000) (688746687/5000000000) hT hi24 (by norm_num)
  have hY := iadd (-154794099/2000000000) (17513569/400000000) u1 u2 (by norm_num)
  have v1 := imul_nn (13426066451/5000000000) (5518638637/2000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-48934391/10000000000) (-1443533/2000000000) hM hi24 (by norm_num)
  have hYI := isub (26859350567/10000000000) (3455265947/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-480535669923/2500000000) (-1918413124083/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2162780761/10000000000) (4329681397/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-47851072769/1250000000) (-186079468707/5000000000) hw hr24 (by norm_num)
  have g2 := imul_nn (805689/2500000000) (10761667/2500000000) hwi hi24 (by norm_num)
  have hZ := iadd (-95701339849/2500000000) (-186057945373/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (13111393/312500000) (107785911/1250000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-19110375581/10000000000) (-285862471/1000000000) hw hi24 (by norm_num)
  have hZI := isub (1639094643/5000000000) (19972662869/10000000000) g3 g4 (by norm_num)
  have hPR2 : (6314962561/5000000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (22401272621/5000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1043482193/2000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (26031030469/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (6314962561/5000000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 24 σ t (65/128) (33/64) (28375/2048) (208791/1048576) (6314962561/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (56777/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (56777/4096) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp134 rp135 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19677408735351236009/2048000000000000000) := imul_nn (78672204993448089/8192000000000000) (19677408735351236009/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (870411/262144) (871669/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6805/2048) (629/262144) (by norm_num) hx2
  have hc2r : (-2460168609/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9831999867/10000000000) := cos_encl2 _ (6805/2048) (isub (-2460168609/2500000000) (-9831999867/10000000000) (imul_py (-983635131/1000000000) (-9836322993/10000000000) pt269.1 hd2.1 (by norm_num)) (imul_nx (-2161563/5000000000) (2161563/5000000000) pt269.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7130161/39062500) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-444528117/2500000000) := sin_encl2 _ (6805/2048) (iadd (-7130161/39062500) (-444528117/2500000000) (imul_py (-450429859/2500000000) (-225214281/1250000000) pt269.2 hd2.1 (by norm_num)) (imul_nx (-1180089/500000000) (1180089/500000000) pt269.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2460168609/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9831999867/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7130161/39062500) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-444528117/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3479204633/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1728681487/2500000000) := imul_px (-3479204633/5000000000) (-1728681487/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-645348657/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-312631219/2500000000) := imul_px (-645348657/5000000000) (-312631219/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (1520795367/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (771318513/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-645348657/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-312631219/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp137 rp138 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62375909913759756223/4096000000000000000) := imul_nn (124692494763724703/8192000000000000) (62375909913759756223/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783843/1048576) (2791837/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5445/2048) (3997/1048576) (by norm_num) hx3
  have hc3r : (-8874214847/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-883874993/1000000000) := cos_encl2 _ (5445/2048) (isub (-8874214847/10000000000) (-883874993/1000000000) (imul_py (-8856514561/10000000000) (-1107056277/1250000000) pt270.1 hd3.1 (by norm_num)) (imul_px (-8850143/5000000000) (8850143/5000000000) pt270.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4609712881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2338632893/5000000000) := sin_encl2 _ (5445/2048) (iadd (4609712881/10000000000) (2338632893/5000000000) (imul_nn (928694493/2000000000) (2321753101/5000000000) pt270.2 hd3.1 (by norm_num)) (imul_nx (-1054987/312500000) (1054987/312500000) pt270.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8874214847/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-883874993/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4609712881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2338632893/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2561765913/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2529720973/5000000000) := imul_px (-2561765913/5000000000) (-2529720973/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2638673443/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2700421449/10000000000) := imul_nn (2638673443/10000000000) (2700421449/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-520485273/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-987083947/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1347976129/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1449896573/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp140 rp141 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3935481747067726303/204800000000000000) := imul_nn (157344409987001733/8192000000000000) (3935481747067726303/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (192459/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (371/1024) (2507/524288) (by norm_num) hx4
  have hc4r : (145840153/156250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4683886221/5000000000) := cos_encl2 _ (371/1024) (isub (145840153/156250000) (4683886221/5000000000) (imul_nn (1870143533/2000000000) (9350824569/10000000000) pt271.1 hd4.1 (by norm_num)) (imul_px (-16947873/10000000000) (16947873/10000000000) pt271.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (43744361/125000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (358901551/1000000000) := sin_encl2 _ (371/1024) (iadd (43744361/125000000) (358901551/1000000000) (imul_nn (1772130967/5000000000) (443037807/1250000000) pt271.2 hd4.1 (by norm_num)) (imul_px (-22356527/5000000000) (22356527/5000000000) pt271.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (145840153/156250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4683886221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (43744361/125000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (358901551/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2308306073/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2341943669/5000000000) := imul_nn (2308306073/5000000000) (2341943669/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (173092547/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1794508183/10000000000) := imul_nn (173092547/1000000000) (1794508183/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1267335527/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (677429861/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3078901599/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (811101189/2500000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp143 rp144 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9137905635432142723/409600000000000000) := imul_nn (365342406122328909/16384000000000000) (9137905635432142723/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3628081/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7075/2048) (5681/1048576) (by norm_num) hx5
  have hc5r : (-9530831859/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1187166001/1250000000) := cos_encl2 _ (7075/2048) (isub (-9530831859/10000000000) (-1187166001/1250000000) (imul_py (-9514149751/10000000000) (-2378502529/2500000000) pt272.1 hd5.1 (by norm_num)) (imul_nx (-4170527/2500000000) (4170527/2500000000) pt272.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-626132371/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3027524689/10000000000) := sin_encl2 _ (7075/2048) (iadd (-626132371/2000000000) (-3027524689/10000000000) (imul_py (-769778967/2500000000) (-769767669/2500000000) pt272.2 hd5.1 (by norm_num)) (imul_nx (-51545987/10000000000) (51545987/10000000000) pt272.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9530831859/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1187166001/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-626132371/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3027524689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4262319237/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4194262567/10000000000) := imul_px (-4262319237/10000000000) (-4194262567/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-87504693/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1337032211/10000000000) := imul_px (-87504693/625000000) (-1337032211/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1727648183/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1484543123/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1678826511/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (381474509/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp146 rp147 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20346145476882362053/819200000000000000) := imul_nn (406729399514556467/16384000000000000) (20346145476882362053/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6265097/1048576) (6277879/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12249/2048) (6391/1048576) (by norm_num) hx6
  have hc6r : (9528437391/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9564897633/10000000000) := cos_encl2 _ (12249/2048) (isub (9528437391/10000000000) (9564897633/10000000000) (imul_nn (190931577/200000000) (4773378087/5000000000) pt273.1 hd6.1 (by norm_num)) (imul_nx (-18141459/10000000000) (18141459/10000000000) pt273.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1517334541/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2918240123/10000000000) := sin_encl2 _ (12249/2048) (iadd (-1517334541/5000000000) (-2918240123/10000000000) (imul_py (-1488241123/5000000000) (-2976426959/10000000000) pt273.2 hd6.1 (by norm_num)) (imul_px (-14546709/2500000000) (14546709/2500000000) pt273.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528437391/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9564897633/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1517334541/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2918240123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3835893797/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (390485439/1000000000) := imul_nn (3835893797/10000000000) (390485439/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-154862359/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-587402673/5000000000) := imul_px (-154862359/1250000000) (-587402673/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1054122807/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2420311267/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (439927639/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (732567199/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp149 rp150 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27620735133241023627/1024000000000000000) := imul_nn (441721603835344033/16384000000000000) (27620735133241023627/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1916095/1048576) (1930049/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (939/512) (6977/1048576) (by norm_num) hx7
  have hc7r : (-66646201/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-253729713/1000000000) := cos_encl2 _ (939/512) (isub (-66646201/250000000) (-253729713/1000000000) (imul_py (-2601601381/10000000000) (-2601543789/10000000000) pt274.1 hd7.1 (by norm_num)) (imul_px (-64246659/10000000000) (64246659/10000000000) pt274.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (301191581/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9672965333/10000000000) := sin_encl2 _ (939/512) (iadd (301191581/312500000) (9672965333/10000000000) (imul_nn (9655441091/10000000000) (4827827417/5000000000) pt274.2 hd7.1 (by norm_num)) (imul_nx (-17310499/10000000000) (17310499/10000000000) pt274.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-66646201/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-253729713/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (301191581/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9672965333/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1007596231/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-944538853/10000000000) := imul_px (-1007596231/10000000000) (-944538853/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3587908057/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1828019313/5000000000) := imul_nn (3587908057/10000000000) (1828019313/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1100649383/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (737886207/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (251739731/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (175544233/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp152 rp153 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118064452412006636879/4096000000000000000) := imul_nn (472033229961110527/16384000000000000) (118064452412006636879/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3856187/1048576) (3870917/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3773/1024) (7365/1048576) (by norm_num) hx8
  have hc8r : (-2149507691/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4262618617/5000000000) := cos_encl2 _ (3773/1024) (isub (-2149507691/2500000000) (-4262618617/5000000000) (imul_py (-2140434899/2500000000) (-4280764201/5000000000) pt275.1 hd8.1 (by norm_num)) (imul_nx (-1134099/312500000) (1134099/312500000) pt275.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5227012769/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1276653307/2500000000) := sin_encl2 _ (3773/1024) (iadd (-5227012769/10000000000) (-1276653307/2500000000) (imul_py (-206675069/400000000) (-645843659/1250000000) pt275.2 hd8.1 (by norm_num)) (imul_nx (-15034011/2500000000) (15034011/2500000000) pt275.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2149507691/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4262618617/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5227012769/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1276653307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-3039864159/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-185347143/625000000) := imul_px (-3039864159/10000000000) (-185347143/625000000) hp8 hc8 (by norm_num)
  have hi8 : (-369605767/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-177636567/1000000000) := imul_px (-369605767/2000000000) (-177636567/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-242401847/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-744890937/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2179806861/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (522448031/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp155 rp156 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124751819827469151247/4096000000000000000) := imul_nn (124692494763777367/4096000000000000) (124751819827469151247/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5567453/1048576) (5582883/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10889/2048) (7715/1048576) (by norm_num) hx9
  have hc9r : (5622862297/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (574409029/1000000000) := cos_encl2 _ (10889/2048) (isub (5622862297/10000000000) (574409029/1000000000) (imul_nn (2841699687/5000000000) (5683553213/10000000000) pt276.1 hd9.1 (by norm_num)) (imul_nx (-60537077/10000000000) (60537077/10000000000) pt276.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269649507/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-511612013/625000000) := sin_encl2 _ (10889/2048) (iadd (-8269649507/10000000000) (-511612013/625000000) (imul_py (-822783221/1000000000) (-1645521901/2000000000) pt276.2 hd9.1 (by norm_num)) (imul_px (-41817297/10000000000) (41817297/10000000000) pt276.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5622862297/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (574409029/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269649507/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-511612013/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1842387531/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1914697677/10000000000) := imul_nn (1842387531/10000000000) (1914697677/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2756551151/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-33526967/125000000) := imul_px (-2756551151/10000000000) (-33526967/125000000) hp9 hs9 (by norm_num)
  have hS9 : (-19365449/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (424915803/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-57674429/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-13983441/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp158 rp159 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65366936912486797413/2048000000000000000) := imul_nn (52268681610943597/1638400000000000) (65366936912486797413/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (254983/524288) (263161/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (253/512) (4089/524288) (by norm_num) hx10
  have hc10r : (4383254483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (69068403/78125000) := cos_encl2 _ (253/512) (isub (4383254483/5000000000) (69068403/78125000) (imul_nn (4401749199/5000000000) (1100470769/1250000000) pt277.1 hd10.1 (by norm_num)) (imul_px (-4623679/1250000000) (4623679/1250000000) pt277.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4673946403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (481141441/1000000000) := sin_encl2 _ (253/512) (iadd (4673946403/10000000000) (481141441/1000000000) (imul_nn (1185652071/2500000000) (4742752529/10000000000) pt277.2 hd10.1 (by norm_num)) (imul_px (-68661881/10000000000) (68661881/10000000000) pt277.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4383254483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (69068403/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4673946403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (481141441/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (85087147/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2795693687/10000000000) := imul_nn (85087147/312500000) (2795693687/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1451680311/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1521503537/10000000000) := imul_nn (1451680311/10000000000) (1521503537/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2625961459/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (322060949/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (874936021/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (362896583/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp161 rp162 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136145299903723755351/4096000000000000000) := imul_nn (272161113462508759/8192000000000000) (136145299903723755351/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (238947/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3717/2048) (1059/131072) (by norm_num) hx11
  have hc11r : (-2495667711/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338790309/10000000000) := cos_encl2 _ (3717/2048) (isub (-2495667711/10000000000) (-2338790309/10000000000) (imul_py (-120863423/500000000) (-60429739/250000000) pt215.1 hd11.1 (by norm_num)) (imul_px (-78399251/10000000000) (78399251/10000000000) pt215.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4841798131/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30384293/31250000) := sin_encl2 _ (3717/2048) (iadd (4841798131/5000000000) (30384293/31250000) (imul_nn (9703126653/10000000000) (9703443369/10000000000) pt215.2 hd11.1 (by norm_num)) (imul_nx (-19530391/10000000000) (19530391/10000000000) pt215.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2495667711/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338790309/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4841798131/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (30384293/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-47029527/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-173020997/2500000000) := imul_px (-47029527/625000000) (-173020997/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (716381231/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1465794039/5000000000) := imul_nn (716381231/2500000000) (1465794039/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1873489027/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1264262751/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (748092189/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (438317441/1000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp164 rp165 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141085544855063977861/4096000000000000000) := imul_nn (564073809501663301/16384000000000000) (141085544855063977861/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (197409/65536) (198495/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (3093/1024) (543/65536) (by norm_num) hx12
  have hc12r : (-1987357969/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9916433077/10000000000) := cos_encl2 _ (3093/1024) (isub (-1987357969/2000000000) (-9916433077/10000000000) (imul_py (-992678183/1000000000) (-2481610273/2500000000) pt278.1 hd12.1 (by norm_num)) (imul_px (-2001603/2000000000) (2001603/2000000000) pt278.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1125601727/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1290140337/10000000000) := sin_encl2 _ (3093/1024) (iadd (1125601727/10000000000) (1290140337/10000000000) (imul_nn (1207850301/10000000000) (1207891763/10000000000) pt278.2 hd12.1 (by norm_num)) (imul_nx (-41124287/5000000000) (41124287/5000000000) pt278.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1987357969/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9916433077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1125601727/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1290140337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-179281617/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2807588767/10000000000) := imul_px (-179281617/625000000) (-2807588767/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (63737167/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (18621583/500000000) := imul_nn (63737167/2000000000) (18621583/500000000) hp12 hs12 (by norm_num)
  have hS12 : (-199003369/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-55812653/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (202957339/500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (475560607/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp167 rp168 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14563012966864438811/409600000000000000) := imul_nn (582243504143555973/16384000000000000) (14563012966864438811/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2160797/524288) (2169699/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4229/1024) (4451/524288) (by norm_num) hx13
  have hc13r : (-2786040439/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-678761433/1250000000) := cos_encl2 _ (4229/1024) (isub (-2786040439/5000000000) (-678761433/1250000000) (imul_py (-2750592647/5000000000) (-687623381/1250000000) pt279.1 hd13.1 (by norm_num)) (imul_nx (-2215487/312500000) (2215487/312500000) pt279.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8397568757/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2075965499/2500000000) := sin_encl2 _ (4229/1024) (iadd (-8397568757/10000000000) (-2075965499/2500000000) (imul_py (-4175432923/5000000000) (-8350564907/10000000000) pt279.2 hd13.1 (by norm_num)) (imul_nx (-46702911/10000000000) (46702911/10000000000) pt279.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2786040439/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-678761433/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8397568757/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2075965499/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-193177251/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1476157039/10000000000) := imul_px (-193177251/1250000000) (-1476157039/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2329067769/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1128692253/5000000000) := imul_px (-2329067769/10000000000) (-1128692253/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2540434853/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-109701269/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1730079011/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (624555391/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp170 rp171 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18729719750452032763/512000000000000000) := imul_nn (7488325172780633/204800000000000) (18729719750452032763/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5397977/1048576) (5416487/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10561/2048) (9255/1048576) (by norm_num) hx14
  have hc14r : (4218845739/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (875679209/2000000000) := cos_encl2 _ (10561/2048) (isub (4218845739/10000000000) (875679209/2000000000) (imul_nn (4298537171/10000000000) (4298704613/10000000000) pt280.1 hd14.1 (by norm_num)) (imul_nx (-9961429/1250000000) (9961429/1250000000) pt280.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2266711799/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2247653143/2500000000) := sin_encl2 _ (10561/2048) (iadd (-2266711799/2500000000) (-2247653143/2500000000) (imul_py (-9028905729/10000000000) (-9028554039/10000000000) pt280.2 hd14.1 (by norm_num)) (imul_px (-37941467/10000000000) (37941467/10000000000) pt280.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4218845739/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (875679209/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2266711799/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2247653143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (276131051/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (292544049/2500000000) := imul_nn (276131051/2500000000) (292544049/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-605804537/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2353807133/10000000000) := imul_px (-605804537/2500000000) (-2353807133/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1435910649/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-146261027/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-693139137/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (144414431/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp173 rp174 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600605336984495843/16000000000000000) := imul_nn (614727395649988517/16384000000000000) (600605336984495843/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (1600041/262144) (1604823/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (12519/2048) (2391/262144) (by norm_num) hx15
  have hc15r : (9839306917/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1974129887/2000000000) := cos_encl2 _ (12519/2048) (isub (9839306917/10000000000) (1974129887/2000000000) (imul_nn (1231846651/1250000000) (1231897893/1250000000) pt281.1 hd15.1 (by norm_num)) (imul_nx (-15466291/10000000000) (15466291/10000000000) pt281.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-357115747/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-401432777/2500000000) := sin_encl2 _ (12519/2048) (iadd (-357115747/2000000000) (-401432777/2500000000) (imul_py (-1695690189/10000000000) (-847809827/5000000000) pt281.2 hd15.1 (by norm_num)) (imul_px (-44944273/5000000000) (44944273/5000000000) pt281.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839306917/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1974129887/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-357115747/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-401432777/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2487312743/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2548592171/10000000000) := imul_nn (2487312743/10000000000) (2548592171/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-461034709/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-101479593/2500000000) := imul_px (-461034709/10000000000) (-101479593/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (525701047/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1963548063/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-577086923/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-261503941/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp176 rp177 h1 h2
  have hx16r : (314688819974108567/8192000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39354817470664715313/1024000000000000000) := imul_nn (314688819974108567/8192000000000000) (39354817470664715313/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (374817/524288) (384479/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1483/2048) (4831/524288) (by norm_num) hx16
  have hc16r : (3714729171/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3775931493/5000000000) := cos_encl2 _ (1483/2048) (isub (3714729171/5000000000) (3775931493/5000000000) (imul_nn (7490501661/10000000000) (7490819667/10000000000) pt282.1 hd16.1 (by norm_num)) (imul_px (-61043319/10000000000) (61043319/10000000000) pt282.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6555468599/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6693796677/10000000000) := sin_encl2 _ (1483/2048) (iadd (6555468599/10000000000) (6693796677/10000000000) (imul_nn (3312246009/5000000000) (3312386629/5000000000) pt282.2 hd16.1 (by norm_num)) (imul_px (-69023419/10000000000) (69023419/10000000000) pt282.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3714729171/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3775931493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6555468599/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6693796677/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (181756389/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1887966647/10000000000) := imul_nn (181756389/1000000000) (1887966647/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (320749709/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (104590623/625000000) := imul_nn (320749709/2000000000) (104590623/625000000) hp16 hs16 (by norm_num)
  have hS16 : (89655187/312500000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (385151471/1000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (449574699/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1411946027/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp179 rp180 h1 h2
  have hx17r : (160784857275136913/4096000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (160861354035530591247/4096000000000000000) := imul_nn (160784857275136913/4096000000000000) (160861354035530591247/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1630535/1048576) (1650361/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (801/512) (9913/1048576) (by norm_num) hx17
  have hc17r : (-31107077/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (157967427/10000000000) := cos_encl2 _ (801/512) (isub (-31107077/10000000000) (157967427/10000000000) (imul_nn (63428757/10000000000) (63431593/10000000000) pt283.1 hd17.1 (by norm_num)) (imul_px (-47267917/5000000000) (47267917/5000000000) pt283.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (999875229/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1250049811/1250000000) := sin_encl2 _ (801/512) (iadd (999875229/1000000000) (1250049811/1250000000) (imul_nn (4999675979/5000000000) (499989941/500000000) pt283.2 hd17.1 (by norm_num)) (imul_px (-149917/2500000000) (149917/2500000000) pt283.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-31107077/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (157967427/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (999875229/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1250049811/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-7544579/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (2394547/625000000) := imul_px (-7544579/10000000000) (2394547/625000000) hp17 hc17 (by norm_num)
  have hi17 : (23719647/100000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2425454347/10000000000) := imul_nn (23719647/100000000) (2425454347/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (572284281/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1944913731/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2821539399/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1918700187/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp198 rp199 h1 h2
  have hx18r : (82014298630276981/2048000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8205331864906068781/204800000000000000) := imul_nn (82014298630276981/2048000000000000) (8205331864906068781/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (615225/262144) (620231/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2413/1024) (2503/262144) (by norm_num) hx18
  have hc18r : (-3570170057/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7005019819/10000000000) := cos_encl2 _ (2413/1024) (isub (-3570170057/5000000000) (-7005019819/10000000000) (imul_py (-7072841171/10000000000) (-3536259381/5000000000) pt284.1 hd18.1 (by norm_num)) (imul_px (-67498943/10000000000) (67498943/10000000000) pt284.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1750359737/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (356841341/500000000) := sin_encl2 _ (2413/1024) (iadd (1750359737/2500000000) (356841341/500000000) (imul_nn (88362147/125000000) (883661751/1250000000) pt284.2 hd18.1 (by norm_num)) (imul_nx (-16883203/2500000000) (16883203/2500000000) pt284.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-3570170057/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7005019819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1750359737/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (356841341/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-168299527/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-807116159/5000000000) := imul_px (-168299527/1000000000) (-807116159/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (201675893/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (841083589/5000000000) := imul_nn (201675893/1250000000) (841083589/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (235685227/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (284449393/1250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4434946543/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (86243243/156250000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp286 rp287 h1 h2
  have hx19r : (668387648270568273/16384000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20897051490022979509/512000000000000000) := imul_nn (668387648270568273/16384000000000000) (20897051490022979509/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3246421/1048576) (3267243/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (6361/2048) (10411/1048576) (by norm_num) hx19
  have hc19r : (-624824287/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4994810597/5000000000) := cos_encl2 _ (6361/2048) (isub (-624824287/625000000) (-4994810597/5000000000) (imul_py (-1998730237/2000000000) (-9993158601/10000000000) pt285.1 hd19.1 (by norm_num)) (imul_px (-3537407/10000000000) (3537407/10000000000) pt285.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (128519623/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (113876201/2500000000) := sin_encl2 _ (6361/2048) (iadd (128519623/5000000000) (113876201/2500000000) (imul_nn (89065811/2500000000) (178140403/5000000000) pt285.2 hd19.1 (by norm_num)) (imul_nx (-49611999/5000000000) (49611999/5000000000) pt285.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-624824287/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4994810597/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (128519623/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (113876201/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1146756977/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2239657693/10000000000) := imul_px (-1146756977/5000000000) (-2239657693/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (57627803/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (52250021/5000000000) := imul_nn (57627803/10000000000) (52250021/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1115087819/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (35937451/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2246287173/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2812033797/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-8984363/5000000000) (55754391/1000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (31122264909/5000000000) (77958419381/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-21788382563/5000000000) (-42553496167/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (9324897983/5000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (8990616781/2500000000) := iadd (9324897983/5000000000) (8990616781/2500000000) (iadd (15556640273/2500000000) (78515963291/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7728435193/5000000000) (19925983/400000000) hT hS19 (by norm_num)
  have f2 := imul_py (-2812033797/10000000000) (-442237787/2000000000) hM hI19 (by norm_num)
  have f3 := icmul (1094928257/10000000000) (992750399/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-15231182249/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (443051023/2000000000) := isub (-15231182249/10000000000) (443051023/2000000000) (isub (-13245681451/10000000000) (827545843/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1722393/15625000) (1146756977/10000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (159686417/2000000000) (362133721/2500000000) hT hi19 (by norm_num)
  have hY := iadd (380152721/2000000000) (2595291861/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3973963677/1250000000) (-31030413593/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-52250021/10000000000) (-7090921/2500000000) hM hi19 (by norm_num)
  have hYI := isub (-7940836433/2500000000) (-7744540893/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-480992729813/2500000000) (-961032887697/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (2165870667/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (430476940031/10000000000) (689477211/15625000) hw hr19 (by norm_num)
  have g2 := imul_nn (0) (11316679/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (430476940031/10000000000) (220644024199/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-24837273/500000000) (0) hwi hr19 (by norm_num)
  have g4 := imul_py (-20105504187/10000000000) (-2215288557/2000000000) hw hi19 (by norm_num)
  have hZI := isub (423187893/400000000) (20105504187/10000000000) g3 g4 (by norm_num)
  have hPR2 : (19240206789/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (36947559219/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (152150859/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (18185110017/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19240206789/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (152150859/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (1/2) (65/128) (56777/4096) (15035/65536) (19240206789/10000000000) (152150859/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (56777/4096) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56777/4096) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp134 rp135 h1 h2
  have hx2r : (19677408735299568939/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (19677408735299568939/2048000000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3486307/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3407/1024) (2461/1048576) (by norm_num) hx2
  have hc2r : (-2458167169/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9823981539/10000000000) := cos_encl2 _ (3407/1024) (isub (-2458167169/2500000000) (-9823981539/10000000000) (imul_py (-9828338643/10000000000) (-2457077893/2500000000) pt288.1 hd2.1 (by norm_num)) (imul_nx (-4330033/10000000000) (4330033/10000000000) pt288.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1867995091/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-455463983/2500000000) := sin_encl2 _ (3407/1024) (iadd (-1867995091/10000000000) (-455463983/2500000000) (imul_py (-1844928053/10000000000) (-184492297/1000000000) pt288.2 hd2.1 (by norm_num)) (imul_nx (-11533519/5000000000) (11533519/5000000000) pt288.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2458167169/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9823981539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1867995091/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-455463983/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3476374169/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1381817351/2000000000) := imul_px (-3476374169/5000000000) (-1381817351/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-330218077/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1281289123/10000000000) := imul_px (-330218077/2500000000) (-1281289123/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1523625831/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (618182649/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-330218077/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1281289123/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp137 rp138 h1 h2
  have hx3r : (31187954956828182653/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (31187954956828182653/2048000000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2790981/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5459/2048) (4027/1048576) (by norm_num) hx3
  have hc3r : (-1113206289/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8870384341/10000000000) := cos_encl2 _ (5459/2048) (isub (-1113206289/1250000000) (-8870384341/10000000000) (imul_py (-88880501/100000000) (-8887984553/10000000000) pt289.1 hd3.1 (by norm_num)) (imul_px (-4400053/2500000000) (4400053/2500000000) pt289.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687719/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4616989679/10000000000) := sin_encl2 _ (5459/2048) (iadd (4548687719/10000000000) (4616989679/10000000000) (imul_nn (22914109/50000000) (2291427799/5000000000) pt289.2 hd3.1 (by norm_num)) (imul_nx (-34134081/10000000000) (34134081/10000000000) pt289.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1113206289/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8870384341/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687719/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4616989679/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2570840553/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5077549989/10000000000) := imul_px (-2570840553/5000000000) (-5077549989/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2603741663/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (666405253/2500000000) := imul_nn (2603741663/10000000000) (666405253/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-523607361/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-248329593/1250000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (256573871/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1384331889/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp140 rp141 h1 h2
  have hx4r : (39354817470625539183/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (39354817470625539183/2048000000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (384179/1048576) (394061/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (95/256) (4941/1048576) (by norm_num) hx4
  have hc4r : (9302121509/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9336400451/10000000000) := cos_encl2 _ (95/256) (isub (9302121509/10000000000) (9336400451/10000000000) (imul_nn (291225289/312500000) (1164914089/1250000000) pt290.1 hd4.1 (by norm_num)) (imul_px (-17087739/10000000000) (17087739/10000000000) pt290.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (716479129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (458782883/1250000000) := sin_encl2 _ (95/256) (iadd (716479129/2000000000) (458782883/1250000000) (imul_nn (453288653/1250000000) (725269897/2000000000) pt290.2 hd4.1 (by norm_num)) (imul_px (-43913579/10000000000) (43913579/10000000000) pt290.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9302121509/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9336400451/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (716479129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (458782883/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2300479233/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4668201339/10000000000) := imul_nn (2300479233/5000000000) (4668201339/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (177190263/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (183513197/1000000000) := imul_nn (177190263/1000000000) (183513197/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (1253264511/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (536312919/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (610954397/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3219463859/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp143 rp144 h1 h2
  have hx5r : (91379056354217922759/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (91379056354217922759/4096000000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (906961/262144) (909871/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7097/2048) (1455/262144) (by norm_num) hx5
  have hc5r : (-9498181557/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9462722433/10000000000) := cos_encl2 _ (7097/2048) (isub (-9498181557/10000000000) (-9462722433/10000000000) (imul_py (-2370131253/2500000000) (-4740189489/5000000000) pt291.1 hd5.1 (by norm_num)) (imul_nx (-3531309/2000000000) (3531309/2000000000) pt291.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-808439897/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1564234733/5000000000) := sin_encl2 _ (7097/2048) (iadd (-808439897/2500000000) (-1564234733/5000000000) (imul_py (-795284757/2500000000) (-1590545013/5000000000) pt291.2 hd5.1 (by norm_num)) (imul_nx (-657757/125000000) (657757/125000000) pt291.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9498181557/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9462722433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-808439897/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1564234733/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4247717573/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4178979861/10000000000) := imul_px (-4247717573/10000000000) (-4178979861/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-723090907/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1381612003/10000000000) := imul_px (-723090907/5000000000) (-1381612003/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1741188551/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-748707633/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1608590171/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (114865741/625000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp146 rp147 h1 h2
  have hx6r : (101730727384308249017/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (101730727384308249017/4096000000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (392367/65536) (393169/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6137/1024) (401/65536) (by norm_num) hx6
  have hc6r : (1912940121/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799938011/5000000000) := cos_encl2 _ (6137/1024) (isub (1912940121/2000000000) (4799938011/5000000000) (imul_nn (9582198623/10000000000) (2395594501/2500000000) pt292.1 hd6.1 (by norm_num)) (imul_nx (-8749009/5000000000) (8749009/5000000000) pt292.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2918358237/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1400519941/5000000000) := sin_encl2 _ (6137/1024) (iadd (-2918358237/10000000000) (-1400519941/5000000000) (imul_py (-2859725827/10000000000) (-714918073/2500000000) pt292.2 hd6.1 (by norm_num)) (imul_px (-5863241/1000000000) (5863241/1000000000) pt292.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1912940121/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799938011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2918358237/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1400519941/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (962623099/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1959567131/5000000000) := imul_nn (962623099/2500000000) (1959567131/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1191415153/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-563811833/5000000000) := imul_px (-1191415153/10000000000) (-563811833/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (421860769/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (605429749/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (208587509/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (71022819/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp149 rp150 h1 h2
  have hx7r : (110482940532860476483/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (110482940532860476483/4096000000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (241255/131072) (242969/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3783/2048) (857/131072) (by norm_num) hx7
  have hc7r : (-2791570551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2665706799/10000000000) := cos_encl2 _ (3783/2048) (isub (-2791570551/10000000000) (-2665706799/10000000000) (imul_py (-2728667839/10000000000) (-2728609511/10000000000) pt293.1 hd7.1 (by norm_num)) (imul_px (-7862839/1250000000) (7862839/1250000000) pt293.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2400617883/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9638359371/10000000000) := sin_encl2 _ (3783/2048) (iadd (2400617883/2500000000) (9638359371/10000000000) (imul_nn (962031263/1000000000) (9620518273/10000000000) pt293.2 hd7.1 (by norm_num)) (imul_nx (-8920549/5000000000) (8920549/5000000000) pt293.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2791570551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2665706799/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2400617883/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9638359371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1055114891/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-99234087/1000000000) := imul_px (-1055114891/10000000000) (-99234087/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (71492671/200000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3642958797/10000000000) := imul_nn (71492671/200000000) (3642958797/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (527094477/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (714689063/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (498976071/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4353186987/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp152 rp153 h1 h2
  have hx8r : (118064452411902962077/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (118064452411902962077/4096000000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1935243/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3787/1024) (3701/524288) (by norm_num) hx8
  have hc8r : (-852759709/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8452792841/10000000000) := cos_encl2 _ (3787/1024) (isub (-852759709/1000000000) (-8452792841/10000000000) (imul_py (-132660949/156250000) (-1698017839/2000000000) pt294.1 hd8.1 (by norm_num)) (imul_nx (-18648177/5000000000) (18648177/5000000000) pt294.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671689541/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5223379723/10000000000) := sin_encl2 _ (3787/1024) (iadd (-2671689541/5000000000) (-5223379723/10000000000) (imul_py (-5283445223/10000000000) (-2641656791/5000000000) pt294.2 hd8.1 (by norm_num)) (imul_nx (-59933859/10000000000) (59933859/10000000000) pt294.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-852759709/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8452792841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671689541/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5223379723/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-753740521/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2940354077/10000000000) := imul_px (-753740521/2500000000) (-2940354077/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-472292639/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-454245897/2500000000) := imul_px (-472292639/2500000000) (-454245897/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-196077313/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1510975951/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (525659503/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2536203399/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp155 rp156 h1 h2
  have hx9r : (31187954956841354917/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (31187954956841354917/1024000000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5582873/1048576) (5598183/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10919/2048) (7655/1048576) (by norm_num) hx9
  have hc9r : (574385731/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862916081/10000000000) := cos_encl2 _ (10919/2048) (isub (574385731/1000000000) (5862916081/10000000000) (imul_nn (580330937/1000000000) (5803464021/10000000000) pt295.1 hd9.1 (by norm_num)) (imul_nx (-2972603/500000000) (2972603/500000000) pt295.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4093032377/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101112791/10000000000) := sin_encl2 _ (10919/2048) (iadd (-4093032377/5000000000) (-8101112791/10000000000) (imul_py (-8143697279/10000000000) (-4071740133/5000000000) pt295.2 hd9.1 (by norm_num)) (imul_px (-1694699/400000000) (1694699/400000000) pt295.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (574385731/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862916081/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4093032377/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101112791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1882032767/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1954306293/10000000000) := imul_nn (1882032767/10000000000) (1954306293/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2728689553/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-530882259/2000000000) := imul_px (-2728689553/10000000000) (-530882259/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (-78740363/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (221665171/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-626051541/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-14775987/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp158 rp159 h1 h2
  have hx10r : (13073387382486980647/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (13073387382486980647/409600000000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (525881/1048576) (542151/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1043/2048) (8135/1048576) (by norm_num) hx10
  have hc10r : (8692883349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4384397589/5000000000) := cos_encl2 _ (1043/2048) (isub (8692883349/10000000000) (4384397589/5000000000) (imul_nn (4365353943/5000000000) (8730970641/10000000000) pt296.1 hd10.1 (by norm_num)) (imul_px (-37824537/10000000000) (37824537/10000000000) pt296.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1201895357/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (98864007/200000000) := sin_encl2 _ (1043/2048) (iadd (1201895357/2500000000) (98864007/200000000) (imul_nn (2437658763/5000000000) (1218866063/2500000000) pt296.2 hd10.1 (by norm_num)) (imul_px (-33868049/5000000000) (33868049/5000000000) pt296.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8692883349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4384397589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1201895357/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (98864007/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1349960667/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1386468899/5000000000) := imul_nn (1349960667/5000000000) (1386468899/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (746592997/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (156317793/1000000000) := imul_nn (746592997/5000000000) (156317793/1000000000) hp10 hs10 (by norm_num)
  have hS10 : (2621180971/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (160813407/500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (867134453/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (722485017/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp161 rp162 h1 h2
  have hx11r : (68072649951809955109/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (68072649951809955109/2048000000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (119449/65536) (120487/65536) hx11r (by norm_num)
  have hd11 := dtrig _ (3749/2048) (519/65536) (by norm_num) hx11
  have hc11r : (-1322559817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-155747929/625000000) := cos_encl2 _ (3749/2048) (isub (-1322559817/5000000000) (-155747929/625000000) (imul_py (-1284291761/5000000000) (-40132859/156250000) pt297.1 hd11.1 (by norm_num)) (imul_px (-4783507/625000000) (4783507/625000000) pt297.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1928769227/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9684832021/10000000000) := sin_encl2 _ (3749/2048) (iadd (1928769227/2000000000) (9684832021/10000000000) (imul_nn (9664187549/10000000000) (9664490607/10000000000) pt297.2 hd11.1 (by norm_num)) (imul_nx (-10170707/5000000000) (10170707/5000000000) pt297.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1322559817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-155747929/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1928769227/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9684832021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-7975339/100000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-184352821/2500000000) := imul_px (-7975339/100000000) (-184352821/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2853762251/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1460043953/5000000000) := imul_nn (2853762251/10000000000) (1460043953/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (1823647071/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (309857107/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (58139011/156250000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (218252897/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp164 rp165 h1 h2
  have hx12r : (141085544854960075951/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (141085544854960075951/4096000000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3175909/1048576) (3193371/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1555/512) (8731/1048576) (by norm_num) hx12
  have hc12r : (-9954149873/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968218541/5000000000) := cos_encl2 _ (1555/512) (isub (-9954149873/10000000000) (-4968218541/5000000000) (imul_py (-9945465861/10000000000) (-4972560547/5000000000) pt298.1 hd12.1 (by norm_num)) (imul_px (-2171003/2500000000) (2171003/2500000000) pt298.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (960085413/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (562872009/5000000000) := sin_encl2 _ (1555/512) (iadd (960085413/10000000000) (562872009/5000000000) (imul_nn (521448319/5000000000) (1042932793/10000000000) pt298.2 hd12.1 (by norm_num)) (imul_nx (-3312449/400000000) (3312449/400000000) pt298.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954149873/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4968218541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (960085413/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (562872009/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2873517283/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1406626199/5000000000) := imul_px (-2873517283/10000000000) (-1406626199/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (67956013/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (162487251/5000000000) := imul_nn (67956013/2500000000) (162487251/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-262467553/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-167197771/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (998180189/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2345016221/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp167 rp168 h1 h2
  have hx13r : (145630129668540429423/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (145630129668540429423/4096000000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2169661/524288) (2178755/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8493/2048) (4547/524288) (by norm_num) hx13
  have hc13r : (-5430903341/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1321060753/2500000000) := cos_encl2 _ (8493/2048) (isub (-5430903341/10000000000) (-1321060753/2500000000) (imul_py (-5357673923/10000000000) (-535747243/1000000000) pt299.1 hd13.1 (by norm_num)) (imul_nx (-36614709/5000000000) (36614709/5000000000) pt299.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8490121783/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8396873083/10000000000) := sin_encl2 _ (8493/2048) (iadd (-8490121783/10000000000) (-8396873083/10000000000) (imul_py (-527728513/625000000) (-4221669329/5000000000) pt299.2 hd13.1 (by norm_num)) (imul_nx (-1858623/400000000) (1858623/400000000) pt299.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5430903341/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1321060753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8490121783/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8396873083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1506262383/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-287301699/2000000000) := imul_px (-1506262383/10000000000) (-287301699/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2354737373/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1141334671/5000000000) := imul_px (-2354737373/10000000000) (-1141334671/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-511226519/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1770904037/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1637983383/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (24073631/100000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp170 rp171 h1 h2
  have hx14r : (1872971975043903083/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (1872971975043903083/51200000000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5416475/1048576) (5434853/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10597/2048) (9189/1048576) (by norm_num) hx14
  have hc14r : (4378123673/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2267596159/5000000000) := cos_encl2 _ (10597/2048) (isub (4378123673/10000000000) (2267596159/5000000000) (imul_nn (445657243/1000000000) (4456743561/10000000000) pt300.1 hd14.1 (by norm_num)) (imul_nx (-78448757/10000000000) (78448757/10000000000) pt300.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8991007407/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2228137997/2500000000) := sin_encl2 _ (10597/2048) (iadd (-8991007407/10000000000) (-2228137997/2500000000) (imul_py (-4475975783/5000000000) (-8951607829/10000000000) pt300.2 hd14.1 (by norm_num)) (imul_px (-39055841/10000000000) (39055841/10000000000) pt300.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4378123673/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2267596159/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8991007407/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2228137997/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (573112157/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (242416357/2000000000) := imul_nn (573112157/5000000000) (242416357/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2402949101/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-233337031/1000000000) := imul_px (-2402949101/10000000000) (-233337031/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1409908281/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-139705563/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-382482859/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7399279/1000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp173 rp174 h1 h2
  have hx15r : (153754966267926863567/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (153754966267926863567/4096000000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6419281/1048576) (6438063/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3139/512) (9391/1048576) (by norm_num) hx15
  have hc15r : (9870222257/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4948898877/5000000000) := cos_encl2 _ (3139/512) (isub (9870222257/10000000000) (4948898877/5000000000) (imul_nn (2470952951/2500000000) (9884208207/10000000000) pt301.1 hd15.1 (by norm_num)) (imul_nx (-13589547/10000000000) (13589547/10000000000) pt301.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-100368621/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1428792023/10000000000) := sin_encl2 _ (3139/512) (iadd (-100368621/625000000) (-1428792023/10000000000) (imul_py (-1517375407/10000000000) (-189664319/1250000000) pt301.2 hd15.1 (by norm_num)) (imul_px (-88522529/10000000000) (88522529/10000000000) pt301.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9870222257/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4948898877/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-100368621/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1428792023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (124756397/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (31945023/125000000) := imul_nn (124756397/500000000) (31945023/125000000) hp15 hc15 (by norm_num)
  have hi15 : (-4146413/100000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-361189323/10000000000) := imul_px (-4146413/100000000) (-361189323/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1085219659/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (499194897/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-589803509/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-287196533/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp176 rp177 h1 h2
  have hx16r : (78709634941277366117/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9843383111134959969/256000000000000000) := imul_nn (78709634941277366117/2048000000000000000) (9843383111134959969/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (48059/65536) (49285/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (1521/2048) (613/65536) (by norm_num) hx16
  have hc16r : (3651519699/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (928733969/1250000000) := cos_encl2 _ (1521/2048) (isub (3651519699/5000000000) (928733969/1250000000) (imul_nn (7366294447/10000000000) (7366616703/10000000000) pt302.1 hd16.1 (by norm_num)) (imul_px (-63255049/10000000000) (63255049/10000000000) pt302.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (334670713/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3415759711/5000000000) := sin_encl2 _ (1521/2048) (iadd (334670713/500000000) (3415759711/5000000000) (imul_nn (1690579731/2500000000) (3381307379/5000000000) pt302.2 hd16.1 (by norm_num)) (imul_px (-8613083/1250000000) (8613083/1250000000) pt302.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3651519699/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (928733969/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (334670713/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3415759711/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1786636399/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (232183603/1250000000) := imul_nn (1786636399/10000000000) (232183603/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (327499193/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (170788067/1000000000) := imul_nn (327499193/2000000000) (170788067/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (1435928029/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (963562103/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (457888947/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1420684137/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp179 rp180 h1 h2
  have hx17r : (40215338508856601363/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40234462698955033311/1024000000000000000) := imul_nn (40215338508856601363/1024000000000000000) (40234462698955033311/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1650093/1048576) (1669715/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1621/1024) (9811/1048576) (by norm_num) hx17
  have hc17r : (-43133967/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1784279/625000000) := cos_encl2 _ (1621/1024) (isub (-43133967/2000000000) (-1784279/625000000) (imul_py (-122111823/10000000000) (-30526619/2500000000) pt303.1 hd17.1 (by norm_num)) (imul_px (-23389503/2500000000) (23389503/2500000000) pt303.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9997674179/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500099237/2500000000) := sin_encl2 _ (1621/1024) (iadd (9997674179/10000000000) (2500099237/2500000000) (imul_nn (9998816719/10000000000) (1249906801/1250000000) pt303.2 hd17.1 (by norm_num)) (imul_nx (-57127/500000000) (57127/500000000) pt303.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-43133967/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1784279/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9997674179/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2500099237/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-1046153/200000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-6772439/10000000000) := imul_px (-1046153/200000000) (-6772439/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (148231809/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1212726987/5000000000) := imul_nn (148231809/625000000) (1212726987/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (352443551/1250000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3847475973/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2829597891/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3846138111/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp198 rp199 h1 h2
  have hx18r : (20513329662252141631/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2052308466694807453/51200000000000000) := imul_nn (20513329662252141631/512000000000000000) (2052308466694807453/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1240429/524288) (1250451/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (4865/2048) (5011/524288) (by norm_num) hx18
  have hc18r : (-7272437869/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7139574967/10000000000) := cos_encl2 _ (4865/2048) (isub (-7272437869/10000000000) (-7139574967/10000000000) (imul_py (-720617099/1000000000) (-3602920923/5000000000) pt304.1 hd18.1 (by norm_num)) (imul_px (-66266879/10000000000) (66266879/10000000000) pt304.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6864141233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7002207103/10000000000) := sin_encl2 _ (4865/2048) (iadd (6864141233/10000000000) (7002207103/10000000000) (imul_nn (6933015827/10000000000) (6933332509/10000000000) pt304.2 hd18.1 (by norm_num)) (imul_nx (-34437297/5000000000) (34437297/5000000000) pt304.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7272437869/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7139574967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6864141233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7002207103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1714131027/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1645239121/10000000000) := imul_px (-1714131027/10000000000) (-1645239121/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (790884173/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (412609247/2500000000) := imul_nn (790884173/5000000000) (412609247/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (1105417381/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (550559213/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4411366237/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5496575099/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp286 rp287 h1 h2
  have hx19r : (167176411920079536723/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5226747242894417317/128000000000000000) := imul_nn (167176411920079536723/4096000000000000000) (5226747242894417317/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1633231/524288) (1643569/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (25/8) (5169/524288) (by norm_num) hx19
  have hc19r : (-500012963/500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-99965017/100000000) := cos_encl2 _ (25/8) (isub (-500012963/500000000) (-99965017/100000000) (imul_py (-9998623451/10000000000) (-9998137509/10000000000) pt305.1 hd19.1 (by norm_num)) (imul_px (-1635809/10000000000) (1635809/10000000000) pt305.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (33666789/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264496203/10000000000) := sin_encl2 _ (25/8) (iadd (33666789/5000000000) (264496203/10000000000) (imul_nn (82955429/5000000000) (165918923/10000000000) pt305.2 hd19.1 (by norm_num)) (imul_nx (-154027/15625000) (154027/15625000) pt305.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-500012963/500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-99965017/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (33666789/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (264496203/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1147109207/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-560300073/2500000000) := imul_px (-1147109207/5000000000) (-560300073/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (3774021/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (60679633/10000000000) := imul_nn (3774021/2500000000) (60679633/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1188801033/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-487043/125000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4426462321/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1389313683/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (9588659/5000000000) (594400517/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (61357727343/10000000000) (77068920361/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-21795074933/5000000000) (-10645701387/2500000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (3557350959/2000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (3508051533/1000000000) := iadd (3557350959/2000000000) (3508051533/1000000000) (iadd (61376904661/10000000000) (38831660439/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-4121621941/2500000000) (-540094539/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1389313683/5000000000) (-2178649423/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (71706399/2500000000) (1152913027/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-1932593921/1250000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (1951707231/10000000000) := isub (-1932593921/1250000000) (1951707231/10000000000) (isub (-14307838341/10000000000) (2238532827/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (68943173/625000000) (1147109207/10000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (209255459/10000000000) (420757553/5000000000) hT hi19 (by norm_num)
  have hY := iadd (1312346227/10000000000) (1988624313/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-31816597361/10000000000) (-31066559809/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-30339817/10000000000) (-7430103/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-15904583629/5000000000) (-3879527499/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-385159761429/2000000000) (-1923892794251/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (433380127/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (17247316369/400000000) (220910154251/5000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (0) (6574337/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (17247316369/400000000) (55229182147/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-248567167/5000000000) (0) hwi hr19 (by norm_num)
  have g4 := imul_py (-2337135297/2000000000) (-1452162361/5000000000) hw hi19 (by norm_num)
  have hZI := isub (601797597/2500000000) (2337135297/2000000000) g3 g4 (by norm_num)
  have hPR2 : (4670898937/2500000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (18181104129/5000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (212239/31250000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (4476885957/2500000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4670898937/2500000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (212239/31250000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (1/2) (65/128) (14201/1024) (15035/65536) (4670898937/2500000000) (212239/31250000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

end RB2_H_c25
end EM

#print axioms EM.RB2_H_c25.tile0
#print axioms EM.RB2_H_c25.tile1
#print axioms EM.RB2_H_c25.tile2
#print axioms EM.RB2_H_c25.tile3
#print axioms EM.RB2_H_c25.tile4
#print axioms EM.RB2_H_c25.tile5
#print axioms EM.RB2_H_c25.tile6
#print axioms EM.RB2_H_c25.tile7
#print axioms EM.RB2_H_c25.tile8
#print axioms EM.RB2_H_c25.tile9
