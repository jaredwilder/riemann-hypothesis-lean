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
namespace RB2_H_c26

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

theorem pt0 : ((-983635131/1000000000) ≤ Real.cos (6805/2048) ∧ Real.cos (6805/2048) ≤ (-9836351309/10000000000)) ∧ ((-450429859/2500000000) ≤ Real.sin (6805/2048) ∧ Real.sin (6805/2048) ≤ (-360343887/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-8856514561/10000000000) ≤ Real.cos (5445/2048) ∧ Real.cos (5445/2048) ≤ (-1729788/1953125)) ∧ ((4643506201/10000000000) ≤ Real.sin (5445/2048) ∧ Real.sin (5445/2048) ≤ (2321753101/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1168853071/1250000000) ≤ Real.cos (371/1024) ∧ Real.cos (371/1024) ≤ (9350824569/10000000000)) ∧ ((708860491/2000000000) ≤ Real.sin (371/1024) ∧ Real.sin (371/1024) ≤ (443037807/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9514149751/10000000000) ≤ Real.cos (7075/2048) ∧ Real.cos (7075/2048) ≤ (-38056599/40000000)) ∧ ((-769778967/2500000000) ≤ Real.sin (7075/2048) ∧ Real.sin (7075/2048) ≤ (-3079115867/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9546756173/10000000000) ≤ Real.cos (12249/2048) ∧ Real.cos (12249/2048) ≤ (4773378087/5000000000)) ∧ ((-1488241123/5000000000) ≤ Real.sin (12249/2048) ∧ Real.sin (12249/2048) ≤ (-595296449/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-2601601381/10000000000) ≤ Real.cos (939/512) ∧ Real.cos (939/512) ≤ (-130080069/500000000)) ∧ ((9655654833/10000000000) ≤ Real.sin (939/512) ∧ Real.sin (939/512) ≤ (4827827417/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-2140434899/2500000000) ≤ Real.cos (3773/1024) ∧ Real.cos (3773/1024) ≤ (-1712347919/2000000000)) ∧ ((-206675069/400000000) ≤ Real.sin (3773/1024) ∧ Real.sin (3773/1024) ≤ (-1291719181/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((1420888303/2500000000) ≤ Real.cos (10889/2048) ∧ Real.cos (10889/2048) ≤ (5683553213/10000000000)) ∧ ((-822783221/1000000000) ≤ Real.sin (10889/2048) ∧ Real.sin (10889/2048) ≤ (-8227832209/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((8803766151/10000000000) ≤ Real.cos (253/512) ∧ Real.cos (253/512) ≤ (1100470769/1250000000)) ∧ ((296422033/625000000) ≤ Real.sin (253/512) ∧ Real.sin (253/512) ≤ (4742752529/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-120863423/500000000) ≤ Real.cos (3717/2048) ∧ Real.cos (3717/2048) ≤ (-2417268459/10000000000)) ∧ ((1212930421/1250000000) ≤ Real.sin (3717/2048) ∧ Real.sin (3717/2048) ≤ (9703443369/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-992678183/1000000000) ≤ Real.cos (3093/1024) ∧ Real.cos (3093/1024) ≤ (-9926781829/10000000000)) ∧ ((603945881/5000000000) ≤ Real.sin (3093/1024) ∧ Real.sin (3093/1024) ≤ (1207891763/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2750592647/5000000000) ≤ Real.cos (4229/1024) ∧ Real.cos (4229/1024) ≤ (-5501185293/10000000000)) ∧ ((-4175432923/5000000000) ≤ Real.sin (4229/1024) ∧ Real.sin (4229/1024) ≤ (-1670173169/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1074676153/2500000000) ≤ Real.cos (10561/2048) ∧ Real.cos (10561/2048) ≤ (4298704613/10000000000)) ∧ ((-9028905729/10000000000) ≤ Real.sin (10561/2048) ∧ Real.sin (10561/2048) ≤ (-35269163/39062500)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9855183143/10000000000) ≤ Real.cos (12519/2048) ∧ Real.cos (12519/2048) ≤ (1231897893/1250000000)) ∧ ((-1695690189/10000000000) ≤ Real.sin (12519/2048) ∧ Real.sin (12519/2048) ≤ (-423922547/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((3745409833/5000000000) ≤ Real.cos (1483/2048) ∧ Real.cos (1483/2048) ≤ (7490819667/10000000000)) ∧ ((6624773257/10000000000) ≤ Real.sin (1483/2048) ∧ Real.sin (1483/2048) ≤ (3312386629/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((7928949/1250000000) ≤ Real.cos (801/512) ∧ Real.cos (801/512) ≤ (63431593/10000000000)) ∧ ((9999798819/10000000000) ≤ Real.sin (801/512) ∧ Real.sin (801/512) ≤ (499989941/500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 66 128 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 65 128 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-7072841171/10000000000) ≤ Real.cos (2413/1024) ∧ Real.cos (2413/1024) ≤ (-707284117/1000000000)) ∧ ((7069294007/10000000000) ≤ Real.sin (2413/1024) ∧ Real.sin (2413/1024) ≤ (883661751/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 66 128 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 65 128 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9828338643/10000000000) ≤ Real.cos (3407/1024) ∧ Real.cos (3407/1024) ≤ (-4914169321/5000000000)) ∧ ((-1844928053/10000000000) ≤ Real.sin (3407/1024) ∧ Real.sin (3407/1024) ≤ (-461232013/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt52 : ((-88880501/100000000) ≤ Real.cos (5459/2048) ∧ Real.cos (5459/2048) ≤ (-8888050099/10000000000)) ∧ ((4582855597/10000000000) ≤ Real.sin (5459/2048) ∧ Real.sin (5459/2048) ≤ (2291427799/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt53 : ((9319312711/10000000000) ≤ Real.cos (95/256) ∧ Real.cos (95/256) ≤ (1164914089/1250000000)) ∧ ((906587371/2500000000) ≤ Real.sin (95/256) ∧ Real.sin (95/256) ≤ (725269897/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt54 : ((-2370131253/2500000000) ≤ Real.cos (7097/2048) ∧ Real.cos (7097/2048) ≤ (-9480525011/10000000000)) ∧ ((-795284757/2500000000) ≤ Real.sin (7097/2048) ∧ Real.sin (7097/2048) ≤ (-3181139027/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((9582378003/10000000000) ≤ Real.cos (6137/1024) ∧ Real.cos (6137/1024) ≤ (2395594501/2500000000)) ∧ ((-2859725827/10000000000) ≤ Real.sin (6137/1024) ∧ Real.sin (6137/1024) ≤ (-1429862913/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((-2728667839/10000000000) ≤ Real.cos (3783/2048) ∧ Real.cos (3783/2048) ≤ (-1364333919/5000000000)) ∧ ((75160299/78125000) ≤ Real.sin (3783/2048) ∧ Real.sin (3783/2048) ≤ (9620518273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-132660949/156250000) ≤ Real.cos (3787/1024) ∧ Real.cos (3787/1024) ≤ (-1698060147/2000000000)) ∧ ((-5283445223/10000000000) ≤ Real.sin (3787/1024) ∧ Real.sin (3787/1024) ≤ (-2641722611/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((290173201/500000000) ≤ Real.cos (10919/2048) ∧ Real.cos (10919/2048) ≤ (5803464021/10000000000)) ∧ ((-8143697279/10000000000) ≤ Real.sin (10919/2048) ∧ Real.sin (10919/2048) ≤ (-4071848639/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((109137133/125000000) ≤ Real.cos (1043/2048) ∧ Real.cos (1043/2048) ≤ (8730970641/10000000000)) ∧ ((4875464251/10000000000) ≤ Real.sin (1043/2048) ∧ Real.sin (1043/2048) ≤ (1218866063/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-1284291761/5000000000) ≤ Real.cos (3749/2048) ∧ Real.cos (3749/2048) ≤ (-2568583521/10000000000)) ∧ ((4832245303/5000000000) ≤ Real.sin (3749/2048) ∧ Real.sin (3749/2048) ≤ (9664490607/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-9945465861/10000000000) ≤ Real.cos (1555/512) ∧ Real.cos (1555/512) ≤ (-497273293/500000000)) ∧ ((130366599/1250000000) ≤ Real.sin (1555/512) ∧ Real.sin (1555/512) ≤ (1042932793/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((-5357673923/10000000000) ≤ Real.cos (8493/2048) ∧ Real.cos (8493/2048) ≤ (-2678836961/5000000000)) ∧ ((-527728513/625000000) ≤ Real.sin (8493/2048) ∧ Real.sin (8493/2048) ≤ (-8443656207/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((111418589/250000000) ≤ Real.cos (10597/2048) ∧ Real.cos (10597/2048) ≤ (4456743561/10000000000)) ∧ ((-4475975783/5000000000) ≤ Real.sin (10597/2048) ∧ Real.sin (10597/2048) ≤ (-1790390313/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((4942104103/5000000000) ≤ Real.cos (3139/512) ∧ Real.cos (3139/512) ≤ (9884208207/10000000000)) ∧ ((-1517375407/10000000000) ≤ Real.sin (3139/512) ∧ Real.sin (3139/512) ≤ (-758687703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((3683308351/5000000000) ≤ Real.cos (1521/2048) ∧ Real.cos (1521/2048) ≤ (7366616703/10000000000)) ∧ ((6762614757/10000000000) ≤ Real.sin (1521/2048) ∧ Real.sin (1521/2048) ≤ (3381307379/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-122111823/10000000000) ≤ Real.cos (1621/1024) ∧ Real.cos (1621/1024) ≤ (-61055911/5000000000)) ∧ ((9999254407/10000000000) ≤ Real.sin (1621/1024) ∧ Real.sin (1621/1024) ≤ (1249906801/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((-720617099/1000000000) ≤ Real.cos (4865/2048) ∧ Real.cos (4865/2048) ≤ (-7206170989/10000000000)) ∧ ((1733333127/2500000000) ≤ Real.sin (4865/2048) ∧ Real.sin (4865/2048) ≤ (6933332509/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((-9998623451/10000000000) ≤ Real.cos (25/8) ∧ Real.cos (25/8) ≤ (-199972469/200000000)) ∧ ((82959461/5000000000) ≤ Real.sin (25/8) ∧ Real.sin (25/8) ≤ (165918923/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp69 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 66 128 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp70 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 65 128 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt71 : ((-9848437829/10000000000) ≤ Real.cos (6791/2048) ∧ Real.cos (6791/2048) ≤ (-2462109457/2500000000)) ∧ ((-86721859/500000000) ≤ Real.sin (6791/2048) ∧ Real.sin (6791/2048) ≤ (-1734437179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp72 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp73 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt74 : ((-1760761681/2000000000) ≤ Real.cos (2711/1024) ∧ Real.cos (2711/1024) ≤ (-2200952101/2500000000)) ∧ ((296417131/625000000) ≤ Real.sin (2711/1024) ∧ Real.sin (2711/1024) ≤ (4742674097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp75 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp76 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt77 : ((2350018329/2500000000) ≤ Real.cos (713/2048) ∧ Real.cos (713/2048) ≤ (9400073317/10000000000)) ∧ ((1705771207/5000000000) ≤ Real.sin (713/2048) ∧ Real.sin (713/2048) ≤ (682308483/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp78 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp79 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt80 : ((-4781263587/5000000000) ≤ Real.cos (3521/1024) ∧ Real.cos (3521/1024) ≤ (-9562527173/10000000000)) ∧ ((-2925418613/10000000000) ≤ Real.sin (3521/1024) ∧ Real.sin (3521/1024) ≤ (-731354653/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp81 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt83 : ((9492963/10000000) ≤ Real.cos (12213/2048) ∧ Real.cos (12213/2048) ≤ (9492963001/10000000000)) ∧ ((-3143827837/10000000000) ≤ Real.sin (12213/2048) ∧ Real.sin (12213/2048) ≤ (-785956959/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp84 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt88 : ((-2166473291/2500000000) ≤ Real.cos (469/128) ∧ Real.cos (469/128) ≤ (-8665893163/10000000000)) ∧ ((-4990220003/10000000000) ≤ Real.sin (469/128) ∧ Real.sin (469/128) ≤ (-2495110001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp89 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt91 : ((2752742663/5000000000) ≤ Real.cos (10845/2048) ∧ Real.cos (10845/2048) ≤ (5505485327/10000000000)) ∧ ((-260875987/312500000) ≤ Real.sin (10845/2048) ∧ Real.sin (10845/2048) ≤ (-8348031583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp92 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt94 : ((222757021/250000000) ≤ Real.cos (965/2048) ∧ Real.cos (965/2048) ≤ (8910280841/10000000000)) ∧ ((4539481837/10000000000) ≤ Real.sin (965/2048) ∧ Real.sin (965/2048) ≤ (2269740919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp95 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt97 : ((-136527269/625000000) ≤ Real.cos (917/512) ∧ Real.cos (917/512) ≤ (-2184436303/10000000000)) ∧ ((1951699137/2000000000) ≤ Real.sin (917/512) ∧ Real.sin (917/512) ≤ (4879247843/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp98 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt100 : ((-197886739/200000000) ≤ Real.cos (767/256) ∧ Real.cos (767/256) ≤ (-9894336949/10000000000)) ∧ ((1449860797/10000000000) ≤ Real.sin (767/256) ∧ Real.sin (767/256) ≤ (724930399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp101 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt103 : ((-713927881/1250000000) ≤ Real.cos (4203/1024) ∧ Real.cos (4203/1024) ≤ (-5711423047/10000000000)) ∧ ((-8208510631/10000000000) ≤ Real.sin (4203/1024) ∧ Real.sin (4203/1024) ≤ (-820851063/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp104 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt106 : ((1015908277/2500000000) ≤ Real.cos (2627/512) ∧ Real.cos (2627/512) ≤ (4063633109/10000000000)) ∧ ((-1827423169/2000000000) ≤ Real.sin (2627/512) ∧ Real.sin (2627/512) ≤ (-2284278961/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp107 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt109 : ((4903526069/5000000000) ≤ Real.cos (12465/2048) ∧ Real.cos (12465/2048) ≤ (9807052139/10000000000)) ∧ ((-195492413/1000000000) ≤ Real.sin (12465/2048) ∧ Real.sin (12465/2048) ≤ (-1954924129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp110 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 67 128 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 66 128 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt112 : ((3834571521/5000000000) ≤ Real.cos (1427/2048) ∧ Real.cos (1427/2048) ≤ (7669143043/10000000000)) ∧ ((6417495227/10000000000) ≤ Real.sin (1427/2048) ∧ Real.sin (1427/2048) ≤ (1604373807/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp113 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 67 128 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 66 128 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt115 : ((34656573/1000000000) ≤ Real.cos (1573/1024) ∧ Real.cos (1573/1024) ≤ (346565731/10000000000)) ∧ ((1998798561/2000000000) ≤ Real.sin (1573/1024) ∧ Real.sin (1573/1024) ≤ (4996996403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp116 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 67 128 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 66 128 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt118 : ((-1373965431/2000000000) ≤ Real.cos (149/64) ∧ Real.cos (149/64) ≤ (-3434913577/5000000000)) ∧ ((3633368783/5000000000) ≤ Real.sin (149/64) ∧ Real.sin (149/64) ≤ (7266737567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp119 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 67 128 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp120 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 66 128 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt121 : ((-498946313/500000000) ≤ Real.cos (6301/2048) ∧ Real.cos (6301/2048) ≤ (-9978926259/10000000000)) ∧ ((129773757/2000000000) ≤ Real.sin (6301/2048) ∧ Real.sin (6301/2048) ≤ (324434393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp122 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 67 128 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp123 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 66 128 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt124 : ((-3993945041/5000000000) ≤ Real.cos (1939/512) ∧ Real.cos (1939/512) ≤ (-7987890081/10000000000)) ∧ ((-3008056351/5000000000) ≤ Real.sin (1939/512) ∧ Real.sin (1939/512) ≤ (-6016112701/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp125 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (67/128) 67 128 (3497129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp126 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 66 128 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt127 : ((-1236955057/5000000000) ≤ Real.cos (9139/2048) ∧ Real.cos (9139/2048) ≤ (-2473910113/10000000000)) ∧ ((-4844578639/5000000000) ≤ Real.sin (9139/2048) ∧ Real.sin (9139/2048) ≤ (-9689157277/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp128 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (67/128) 67 128 (852237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp129 : (((21:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (54547/262144) :=
  rpow_hi 21 (by norm_num) (33/64) 66 128 (54547/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt130 : ((1921939143/5000000000) ≤ Real.cos (10459/2048) ∧ Real.cos (10459/2048) ≤ (3843878287/10000000000)) ∧ ((-2307929263/2500000000) ≤ Real.sin (10459/2048) ∧ Real.sin (10459/2048) ≤ (-9231717051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp131 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (67/128) 67 128 (1663471/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp132 : (((22:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1704133/8388608) :=
  rpow_hi 22 (by norm_num) (33/64) 66 128 (1704133/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt133 : ((1693947929/2000000000) ≤ Real.cos (1465/256) ∧ Real.cos (1465/256) ≤ (4234869823/5000000000)) ∧ ((-53163437/100000000) ≤ Real.sin (1465/256) ∧ Real.sin (1465/256) ≤ (-5316343699/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp134 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (67/128) 67 128 (3250425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp135 : (((23:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (832759/4194304) :=
  rpow_hi 23 (by norm_num) (33/64) 66 128 (832759/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp136 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp138 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp139 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp141 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp142 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp144 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp145 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp147 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp148 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp150 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp151 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp153 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp154 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp156 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp159 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 68 128 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 67 128 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 68 128 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 67 128 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 68 128 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 67 128 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (17/32) 68 128 (3510603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (((19:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (898075/4194304) :=
  rpow_hi 19 (by norm_num) (67/128) 67 128 (898075/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (17/32) 68 128 (427029/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((20:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1748567/8388608) :=
  rpow_hi 20 (by norm_num) (67/128) 67 128 (1748567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 21 (by norm_num) (17/32) 68 128 (1664411/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (((21:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3408953/16777216) :=
  rpow_hi 21 (by norm_num) (67/128) 67 128 (3408953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 22 (by norm_num) (17/32) 68 128 (1623781/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (((22:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3326947/16777216) :=
  rpow_hi 22 (by norm_num) (67/128) 67 128 (3326947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt178 : ((-4910068087/5000000000) ≤ Real.cos (6823/2048) ∧ Real.cos (6823/2048) ≤ (-9820136173/10000000000)) ∧ ((-1888101041/10000000000) ≤ Real.sin (6823/2048) ∧ Real.sin (6823/2048) ≤ (-23601263/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp179 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt181 : ((-4460688621/5000000000) ≤ Real.cos (2737/1024) ∧ Real.cos (2737/1024) ≤ (-8921377241/10000000000)) ∧ ((903527047/2000000000) ≤ Real.sin (2737/1024) ∧ Real.sin (2737/1024) ≤ (1129408809/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp182 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt184 : ((9285269253/10000000000) ≤ Real.cos (779/2048) ∧ Real.cos (779/2048) ≤ (4642634627/5000000000)) ∧ ((742530131/2000000000) ≤ Real.sin (779/2048) ∧ Real.sin (779/2048) ≤ (116020333/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp185 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt187 : ((-9447408083/10000000000) ≤ Real.cos (3559/1024) ∧ Real.cos (3559/1024) ≤ (-4723704041/5000000000)) ∧ ((-409772813/1250000000) ≤ Real.sin (3559/1024) ∧ Real.sin (3559/1024) ≤ (-3278182503/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp188 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt190 : ((4807615843/5000000000) ≤ Real.cos (6149/1024) ∧ Real.cos (6149/1024) ≤ (9615231687/10000000000)) ∧ ((-549447709/2000000000) ≤ Real.sin (6149/1024) ∧ Real.sin (6149/1024) ≤ (-171702409/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp191 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt193 : ((-712645039/2500000000) ≤ Real.cos (3809/2048) ∧ Real.cos (3809/2048) ≤ (-570116031/2000000000)) ∧ ((1198137831/1250000000) ≤ Real.sin (3809/2048) ∧ Real.sin (3809/2048) ≤ (9585102649/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp194 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt196 : ((-2104318723/2500000000) ≤ Real.cos (3801/1024) ∧ Real.cos (3801/1024) ≤ (-8417274891/10000000000)) ∧ ((-2699513077/5000000000) ≤ Real.sin (3801/1024) ∧ Real.sin (3801/1024) ≤ (-5399026153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp197 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt199 : ((5922129561/10000000000) ≤ Real.cos (10949/2048) ∧ Real.cos (10949/2048) ≤ (2961064781/5000000000)) ∧ ((-8057814931/10000000000) ≤ Real.sin (10949/2048) ∧ Real.sin (10949/2048) ≤ (-805781493/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp200 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt202 : ((346246989/400000000) ≤ Real.cos (537/1024) ∧ Real.cos (537/1024) ≤ (4328087363/5000000000)) ∧ ((5007058929/10000000000) ≤ Real.sin (537/1024) ∧ Real.sin (537/1024) ≤ (500705893/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp203 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt205 : ((-1359635751/5000000000) ≤ Real.cos (3781/2048) ∧ Real.cos (3781/2048) ≤ (-2719271501/10000000000)) ∧ ((9623178399/10000000000) ≤ Real.sin (3781/2048) ∧ Real.sin (3781/2048) ≤ (12028973/12500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp206 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt208 : ((-4980489561/5000000000) ≤ Real.cos (6253/2048) ∧ Real.cos (6253/2048) ≤ (-9960979121/10000000000)) ∧ ((882550249/10000000000) ≤ Real.sin (6253/2048) ∧ Real.sin (6253/2048) ≤ (3530201/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp209 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt211 : ((-5216764173/10000000000) ≤ Real.cos (8527/2048) ∧ Real.cos (8527/2048) ≤ (-1304191043/2500000000)) ∧ ((-8531434321/10000000000) ≤ Real.sin (8527/2048) ∧ Real.sin (8527/2048) ≤ (-106642929/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp212 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt214 : ((1153351363/2500000000) ≤ Real.cos (10633/2048) ∧ Real.cos (10633/2048) ≤ (4613405453/10000000000)) ∧ ((-8872231407/10000000000) ≤ Real.sin (10633/2048) ∧ Real.sin (10633/2048) ≤ (-4436115703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp215 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt217 : ((9910007201/10000000000) ≤ Real.cos (12593/2048) ∧ Real.cos (12593/2048) ≤ (4955003601/5000000000)) ∧ ((-10708523/80000000) ≤ Real.sin (12593/2048) ∧ Real.sin (12593/2048) ≤ (-669282687/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp218 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt220 : ((3621622511/5000000000) ≤ Real.cos (779/1024) ∧ Real.cos (779/1024) ≤ (7243245023/10000000000)) ∧ ((1378918439/2000000000) ≤ Real.sin (779/1024) ∧ Real.sin (779/1024) ≤ (1723648049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp221 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 65 128 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 64 128 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt223 : ((-153806599/5000000000) ≤ Real.cos (205/128) ∧ Real.cos (205/128) ≤ (-307613197/10000000000)) ∧ ((4997633793/5000000000) ≤ Real.sin (205/128) ∧ Real.sin (205/128) ≤ (9995267587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp224 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 65 128 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 64 128 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt226 : ((-7336887681/10000000000) ≤ Real.cos (613/256) ∧ Real.cos (613/256) ≤ (-11463887/15625000)) ∧ ((6794856817/10000000000) ≤ Real.sin (613/256) ∧ Real.sin (613/256) ≤ (3397428409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp227 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 65 128 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 64 128 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt229 : ((-1249994603/1250000000) ≤ Real.cos (805/256) ∧ Real.cos (805/256) ≤ (-9999956823/10000000000)) ∧ ((-14692961/5000000000) ≤ Real.sin (805/256) ∧ Real.sin (805/256) ≤ (-29385921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp230 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 65 128 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 64 128 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt232 : ((-4905399951/5000000000) ≤ Real.cos (6833/2048) ∧ Real.cos (6833/2048) ≤ (-9810799901/10000000000)) ∧ ((-968014113/5000000000) ≤ Real.sin (6833/2048) ∧ Real.sin (6833/2048) ≤ (-77441129/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((-4477112903/5000000000) ≤ Real.cos (5489/2048) ∧ Real.cos (5489/2048) ≤ (-1790845161/2000000000)) ∧ ((4452172529/10000000000) ≤ Real.sin (5489/2048) ∧ Real.sin (5489/2048) ≤ (445217253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((4625213313/5000000000) ≤ Real.cos (399/1024) ∧ Real.cos (399/1024) ≤ (9250426627/10000000000)) ∧ ((1899316141/5000000000) ≤ Real.sin (399/1024) ∧ Real.sin (399/1024) ≤ (3798632283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-1176456103/1250000000) ≤ Real.cos (1785/512) ∧ Real.cos (1785/512) ≤ (-9411648823/10000000000)) ∧ ((-3379477241/10000000000) ≤ Real.sin (1785/512) ∧ Real.sin (1785/512) ≤ (-84486931/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((2411691233/2500000000) ≤ Real.cos (6161/1024) ∧ Real.cos (6161/1024) ≤ (9646764933/10000000000)) ∧ ((-329296749/1250000000) ≤ Real.sin (6161/1024) ∧ Real.sin (6161/1024) ≤ (-2634373991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((-2972033049/10000000000) ≤ Real.cos (3835/2048) ∧ Real.cos (3835/2048) ≤ (-371504131/1250000000)) ∧ ((2387035551/2500000000) ≤ Real.sin (3835/2048) ∧ Real.sin (3835/2048) ≤ (1909628441/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((-8339982533/10000000000) ≤ Real.cos (7631/2048) ∧ Real.cos (7631/2048) ≤ (-2084995633/2500000000)) ∧ ((-1379417707/2500000000) ≤ Real.sin (7631/2048) ∧ Real.sin (7631/2048) ≤ (-5517670827/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((3017815977/5000000000) ≤ Real.cos (5489/1024) ∧ Real.cos (5489/1024) ≤ (1207126391/2000000000)) ∧ ((-7973151631/10000000000) ≤ Real.sin (5489/1024) ∧ Real.sin (5489/1024) ≤ (-797315163/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((8579395543/10000000000) ≤ Real.cos (1105/2048) ∧ Real.cos (1105/2048) ≤ (1072424443/1250000000)) ∧ ((5137506409/10000000000) ≤ Real.sin (1105/2048) ∧ Real.sin (1105/2048) ≤ (513750641/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt241 : ((-2873972767/10000000000) ≤ Real.cos (1907/1024) ∧ Real.cos (1907/1024) ≤ (-1436986383/5000000000)) ∧ ((1915622933/2000000000) ≤ Real.sin (1907/1024) ∧ Real.sin (1907/1024) ≤ (4789057333/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt242 : ((-9974257511/10000000000) ≤ Real.cos (6287/2048) ∧ Real.cos (6287/2048) ≤ (-997425751/1000000000)) ∧ ((717068409/10000000000) ≤ Real.sin (6287/2048) ∧ Real.sin (6287/2048) ≤ (71706841/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt243 : ((-2535104299/5000000000) ≤ Real.cos (4281/1024) ∧ Real.cos (4281/1024) ≤ (-5070208597/10000000000)) ∧ ((-8619337839/10000000000) ≤ Real.sin (4281/1024) ∧ Real.sin (4281/1024) ≤ (-4309668919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt244 : ((2382174717/5000000000) ≤ Real.cos (2667/512) ∧ Real.cos (2667/512) ≤ (952869887/2000000000)) ∧ ((-4396048637/5000000000) ≤ Real.sin (2667/512) ∧ Real.sin (2667/512) ≤ (-8792097273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt245 : ((9932004449/10000000000) ≤ Real.cos (12629/2048) ∧ Real.cos (12629/2048) ≤ (198640089/200000000)) ∧ ((-291042051/2500000000) ≤ Real.sin (12629/2048) ∧ Real.sin (12629/2048) ≤ (-1164168203/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt246 : ((7117509247/10000000000) ≤ Real.cos (1595/2048) ∧ Real.cos (1595/2048) ≤ (55605541/78125000)) ∧ ((3512159667/5000000000) ≤ Real.sin (1595/2048) ∧ Real.sin (1595/2048) ≤ (1404863867/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt247 : ((-497885489/10000000000) ≤ Real.cos (3319/2048) ∧ Real.cos (3319/2048) ≤ (-31117843/625000000)) ∧ ((9987597811/10000000000) ≤ Real.sin (3319/2048) ∧ Real.sin (3319/2048) ≤ (2496899453/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt248 : ((-3732471921/5000000000) ≤ Real.cos (4943/2048) ∧ Real.cos (4943/2048) ≤ (-7464943841/10000000000)) ∧ ((133078343/200000000) ≤ Real.sin (4943/2048) ∧ Real.sin (4943/2048) ≤ (6653917151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt249 : ((-9997475637/10000000000) ≤ Real.cos (405/128) ∧ Real.cos (405/128) ≤ (-2499368909/2500000000)) ∧ ((-224679557/10000000000) ≤ Real.sin (405/128) ∧ Real.sin (405/128) ≤ (-56169889/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt250 : ((-3711218777/5000000000) ≤ Real.cos (3969/1024) ∧ Real.cos (3969/1024) ≤ (-7422437553/10000000000)) ∧ ((-6701299931/10000000000) ≤ Real.sin (3969/1024) ∧ Real.sin (3969/1024) ≤ (-670129993/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp251 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 65 128 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 64 128 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt253 : ((-794886071/5000000000) ≤ Real.cos (2331/512) ∧ Real.cos (2331/512) ≤ (-1589772141/10000000000)) ∧ ((-4936411261/5000000000) ≤ Real.sin (2331/512) ∧ Real.sin (2331/512) ≤ (-9872822521/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp254 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 65 128 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 64 128 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (56777/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (56777/4096) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19677408735351236009/2048000000000000000) := imul_nn (78672204993448089/8192000000000000) (19677408735351236009/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (870411/262144) (871669/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6805/2048) (629/262144) (by norm_num) hx2
  have hc2r : (-2460168609/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9831999867/10000000000) := cos_encl2 _ (6805/2048) (isub (-2460168609/2500000000) (-9831999867/10000000000) (imul_py (-983635131/1000000000) (-9836322993/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2161563/5000000000) (2161563/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7130161/39062500) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-444528117/2500000000) := sin_encl2 _ (6805/2048) (iadd (-7130161/39062500) (-444528117/2500000000) (imul_py (-450429859/2500000000) (-225214281/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-1180089/500000000) (1180089/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2460168609/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9831999867/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7130161/39062500) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-444528117/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-8651037/12500000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3438691381/5000000000) := imul_px (-8651037/12500000) (-3438691381/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-32093169/250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1243771379/10000000000) := imul_px (-32093169/250000000) (-1243771379/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3848963/12500000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1561308619/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-32093169/250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1243771379/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62375909913759756223/4096000000000000000) := imul_nn (124692494763724703/8192000000000000) (62375909913759756223/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783843/1048576) (2791837/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5445/2048) (3997/1048576) (by norm_num) hx3
  have hc3r : (-8874214847/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-883874993/1000000000) := cos_encl2 _ (5445/2048) (isub (-8874214847/10000000000) (-883874993/1000000000) (imul_py (-8856514561/10000000000) (-1107056277/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8850143/5000000000) (8850143/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4609712881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2338632893/5000000000) := sin_encl2 _ (5445/2048) (iadd (4609712881/10000000000) (2338632893/5000000000) (imul_nn (928694493/2000000000) (2321753101/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-1054987/312500000) (1054987/312500000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8874214847/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-883874993/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4609712881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2338632893/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2539872639/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1003240571/2000000000) := imul_px (-2539872639/5000000000) (-1003240571/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1308061383/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1338671601/5000000000) := imul_nn (1308061383/5000000000) (1338671601/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1000287439/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1893585617/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (666198003/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1433571823/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3935481747067726303/204800000000000000) := imul_nn (157344409987001733/8192000000000000) (3935481747067726303/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (192459/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (371/1024) (2507/524288) (by norm_num) hx4
  have hc4r : (145840153/156250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4683886221/5000000000) := cos_encl2 _ (371/1024) (isub (145840153/156250000) (4683886221/5000000000) (imul_nn (1870143533/2000000000) (9350824569/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16947873/10000000000) (16947873/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (43744361/125000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (358901551/1000000000) := sin_encl2 _ (371/1024) (iadd (43744361/125000000) (358901551/1000000000) (imul_nn (1772130967/5000000000) (443037807/1250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-22356527/5000000000) (22356527/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (145840153/156250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4683886221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (43744361/125000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (358901551/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (182675273/400000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2316716561/5000000000) := imul_nn (182675273/400000000) (2316716561/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (13698239/80000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (887588989/5000000000) := imul_nn (13698239/80000000) (887588989/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2566306947/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (547969501/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3044675881/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3208749801/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9137905635432142723/409600000000000000) := imul_nn (365342406122328909/16384000000000000) (9137905635432142723/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3628081/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7075/2048) (5681/1048576) (by norm_num) hx5
  have hc5r : (-9530831859/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1187166001/1250000000) := cos_encl2 _ (7075/2048) (isub (-9530831859/10000000000) (-1187166001/1250000000) (imul_py (-9514149751/10000000000) (-2378502529/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-4170527/2500000000) (4170527/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-626132371/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3027524689/10000000000) := sin_encl2 _ (7075/2048) (iadd (-626132371/2000000000) (-3027524689/10000000000) (imul_py (-769778967/2500000000) (-769767669/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-51545987/10000000000) (51545987/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9530831859/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1187166001/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-626132371/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3027524689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1052265391/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1035463749/2500000000) := imul_px (-1052265391/2500000000) (-1035463749/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-43205661/312500000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1320325911/10000000000) := imul_px (-43205661/312500000) (-1320325911/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1642754617/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1402007491/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1662094729/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (188842389/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20346145476882362053/819200000000000000) := imul_nn (406729399514556467/16384000000000000) (20346145476882362053/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6265097/1048576) (6277879/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12249/2048) (6391/1048576) (by norm_num) hx6
  have hc6r : (9528437391/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9564897633/10000000000) := cos_encl2 _ (12249/2048) (isub (9528437391/10000000000) (9564897633/10000000000) (imul_nn (190931577/200000000) (4773378087/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-18141459/10000000000) (18141459/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1517334541/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2918240123/10000000000) := sin_encl2 _ (12249/2048) (iadd (-1517334541/5000000000) (-2918240123/10000000000) (imul_py (-1488241123/5000000000) (-2976426959/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14546709/2500000000) (14546709/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528437391/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9564897633/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1517334541/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2918240123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (118205401/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1925287283/5000000000) := imul_nn (118205401/312500000) (1925287283/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1221677433/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-579237463/5000000000) := imul_px (-1221677433/10000000000) (-579237463/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (427963643/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (97942683/400000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (27526081/625000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (182487241/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27620735133241023627/1024000000000000000) := imul_nn (441721603835344033/16384000000000000) (27620735133241023627/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1916095/1048576) (1930049/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (939/512) (6977/1048576) (by norm_num) hx7
  have hc7r : (-66646201/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-253729713/1000000000) := cos_encl2 _ (939/512) (isub (-66646201/250000000) (-253729713/1000000000) (imul_py (-2601601381/10000000000) (-2601543789/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-64246659/10000000000) (64246659/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (301191581/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9672965333/10000000000) := sin_encl2 _ (939/512) (iadd (301191581/312500000) (9672965333/10000000000) (imul_nn (9655441091/10000000000) (4827827417/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-17310499/10000000000) (17310499/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-66646201/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-253729713/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (301191581/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9672965333/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-248098561/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-930288159/10000000000) := imul_px (-248098561/2500000000) (-930288159/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (353377563/1000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (450109823/1250000000) := imul_nn (353377563/1000000000) (450109823/1250000000) hp7 hs7 (by norm_num)
  have hS7 : (1147423971/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (379569729/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1987096463/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1082706887/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118064452412006636879/4096000000000000000) := imul_nn (472033229961110527/16384000000000000) (118064452412006636879/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3856187/1048576) (3870917/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3773/1024) (7365/1048576) (by norm_num) hx8
  have hc8r : (-2149507691/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4262618617/5000000000) := cos_encl2 _ (3773/1024) (isub (-2149507691/2500000000) (-4262618617/5000000000) (imul_py (-2140434899/2500000000) (-4280764201/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-1134099/312500000) (1134099/312500000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5227012769/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1276653307/2500000000) := sin_encl2 _ (3773/1024) (iadd (-5227012769/10000000000) (-1276653307/2500000000) (imul_py (-206675069/400000000) (-645843659/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-15034011/2500000000) (15034011/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2149507691/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4262618617/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5227012769/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1276653307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-186929907/625000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2917766419/10000000000) := imul_px (-186929907/625000000) (-2917766419/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1818248923/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-873870379/5000000000) := imul_px (-1818248923/10000000000) (-873870379/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1843454541/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1399487503/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2155944003/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (258308679/1000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124751819827469151247/4096000000000000000) := imul_nn (124692494763777367/4096000000000000) (124751819827469151247/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5567453/1048576) (5582883/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10889/2048) (7715/1048576) (by norm_num) hx9
  have hc9r : (5622862297/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (574409029/1000000000) := cos_encl2 _ (10889/2048) (isub (5622862297/10000000000) (574409029/1000000000) (imul_nn (2841699687/5000000000) (5683553213/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-60537077/10000000000) (60537077/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269649507/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-511612013/625000000) := sin_encl2 _ (10889/2048) (iadd (-8269649507/10000000000) (-511612013/625000000) (imul_py (-822783221/1000000000) (-1645521901/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-41817297/10000000000) (41817297/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5622862297/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (574409029/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269649507/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-511612013/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1811031353/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (941055409/5000000000) := imul_nn (1811031353/10000000000) (941055409/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-541927303/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2636508873/10000000000) := imul_px (-541927303/2000000000) (-2636508873/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-8105797/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (96524663/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-17302891/312500000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-53422083/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65366936912486797413/2048000000000000000) := imul_nn (52268681610943597/1638400000000000) (65366936912486797413/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (254983/524288) (263161/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (253/512) (4089/524288) (by norm_num) hx10
  have hc10r : (4383254483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (69068403/78125000) := cos_encl2 _ (253/512) (isub (4383254483/5000000000) (69068403/78125000) (imul_nn (4401749199/5000000000) (1100470769/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-4623679/1250000000) (4623679/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4673946403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (481141441/1000000000) := sin_encl2 _ (253/512) (iadd (4673946403/10000000000) (481141441/1000000000) (imul_nn (1185652071/2500000000) (4742752529/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-68661881/10000000000) (68661881/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4383254483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (69068403/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4673946403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (481141441/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1337123343/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1372925793/5000000000) := imul_nn (1337123343/5000000000) (1372925793/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (556953/3906250) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (747188957/5000000000) := imul_nn (556953/3906250) (747188957/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (1320911749/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3228474901/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (27253349/312500000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1440955831/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136145299903723755351/4096000000000000000) := imul_nn (272161113462508759/8192000000000000) (136145299903723755351/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (238947/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3717/2048) (1059/131072) (by norm_num) hx11
  have hc11r : (-2495667711/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338790309/10000000000) := cos_encl2 _ (3717/2048) (isub (-2495667711/10000000000) (-2338790309/10000000000) (imul_py (-120863423/500000000) (-60429739/250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-78399251/10000000000) (78399251/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4841798131/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30384293/31250000) := sin_encl2 _ (3717/2048) (iadd (4841798131/5000000000) (30384293/31250000) (imul_nn (9703126653/10000000000) (9703443369/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19530391/10000000000) (19530391/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2495667711/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338790309/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4841798131/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (30384293/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-369253583/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-679239557/10000000000) := imul_px (-369253583/5000000000) (-679239557/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1406171731/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2877180229/10000000000) := imul_nn (1406171731/5000000000) (2877180229/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (475829083/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (159327209/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (368445063/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (215906803/500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141085544855063977861/4096000000000000000) := imul_nn (564073809501663301/16384000000000000) (141085544855063977861/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (197409/65536) (198495/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (3093/1024) (543/65536) (by norm_num) hx12
  have hc12r : (-1987357969/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9916433077/10000000000) := cos_encl2 _ (3093/1024) (isub (-1987357969/2000000000) (-9916433077/10000000000) (imul_py (-992678183/1000000000) (-2481610273/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-2001603/2000000000) (2001603/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1125601727/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1290140337/10000000000) := sin_encl2 _ (3093/1024) (iadd (1125601727/10000000000) (1290140337/10000000000) (imul_nn (1207850301/10000000000) (1207891763/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-41124287/5000000000) (41124287/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1987357969/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9916433077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1125601727/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1290140337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-703338809/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2753609713/10000000000) := imul_px (-703338809/2500000000) (-2753609713/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (156279371/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (365271193/10000000000) := imul_nn (156279371/5000000000) (365271193/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-113754863/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-204374369/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (999252343/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4683407253/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14563012966864438811/409600000000000000) := imul_nn (582243504143555973/16384000000000000) (14563012966864438811/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2160797/524288) (2169699/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4229/1024) (4451/524288) (by norm_num) hx13
  have hc13r : (-2786040439/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-678761433/1250000000) := cos_encl2 _ (4229/1024) (isub (-2786040439/5000000000) (-678761433/1250000000) (imul_py (-2750592647/5000000000) (-687623381/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-2215487/312500000) (2215487/312500000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8397568757/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2075965499/2500000000) := sin_encl2 _ (4229/1024) (iadd (-8397568757/10000000000) (-2075965499/2500000000) (imul_py (-4175432923/5000000000) (-8350564907/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-46702911/10000000000) (46702911/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2786040439/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-678761433/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8397568757/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2075965499/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-757379087/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-361717777/2500000000) := imul_px (-757379087/5000000000) (-361717777/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2282860963/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-553149891/2500000000) := imul_px (-2282860963/10000000000) (-553149891/2500000000) hp13 hs13 (by norm_num)
  have hS13 : (-1212398539/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1651245477/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1714148409/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2470807689/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18729719750452032763/512000000000000000) := imul_nn (7488325172780633/204800000000000) (18729719750452032763/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5397977/1048576) (5416487/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10561/2048) (9255/1048576) (by norm_num) hx14
  have hc14r : (4218845739/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (875679209/2000000000) := cos_encl2 _ (10561/2048) (isub (4218845739/10000000000) (875679209/2000000000) (imul_nn (4298537171/10000000000) (4298704613/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-9961429/1250000000) (9961429/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2266711799/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2247653143/2500000000) := sin_encl2 _ (10561/2048) (iadd (-2266711799/2500000000) (-2247653143/2500000000) (imul_py (-9028905729/10000000000) (-9028554039/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-37941467/10000000000) (37941467/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4218845739/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (875679209/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2266711799/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2247653143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (540992419/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1146296929/10000000000) := imul_nn (540992419/5000000000) (1146296929/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-237376861/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2305774397/10000000000) := imul_px (-237376861/1000000000) (-2305774397/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-16785153/125000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-126237137/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-659620201/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (41258323/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600605336984495843/16000000000000000) := imul_nn (614727395649988517/16384000000000000) (600605336984495843/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (1600041/262144) (1604823/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (12519/2048) (2391/262144) (by norm_num) hx15
  have hc15r : (9839306917/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1974129887/2000000000) := cos_encl2 _ (12519/2048) (isub (9839306917/10000000000) (1974129887/2000000000) (imul_nn (1231846651/1250000000) (1231897893/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-15466291/10000000000) (15466291/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-357115747/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-401432777/2500000000) := sin_encl2 _ (12519/2048) (iadd (-357115747/2000000000) (-401432777/2500000000) (imul_py (-1695690189/10000000000) (-847809827/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44944273/5000000000) (44944273/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839306917/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1974129887/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-357115747/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-401432777/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (7610133/31250000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (249523887/1000000000) := imul_nn (7610133/31250000) (249523887/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-225691607/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-1589683/40000000) := imul_px (-225691607/5000000000) (-1589683/40000000) hp15 hs15 (by norm_num)
  have hS15 : (13655379/125000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (995145161/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-222200683/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-116193729/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (314688819974108567/8192000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39354817470664715313/1024000000000000000) := imul_nn (314688819974108567/8192000000000000) (39354817470664715313/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (374817/524288) (384479/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1483/2048) (4831/524288) (by norm_num) hx16
  have hc16r : (3714729171/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3775931493/5000000000) := cos_encl2 _ (1483/2048) (isub (3714729171/5000000000) (3775931493/5000000000) (imul_nn (7490501661/10000000000) (7490819667/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-61043319/10000000000) (61043319/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6555468599/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6693796677/10000000000) := sin_encl2 _ (1483/2048) (iadd (6555468599/10000000000) (6693796677/10000000000) (imul_nn (3312246009/5000000000) (3312386629/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-69023419/10000000000) (69023419/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3714729171/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3775931493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6555468599/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6693796677/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (355723483/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1847511563/10000000000) := imul_nn (355723483/2000000000) (1847511563/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (196172959/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1637591517/10000000000) := imul_nn (196172959/1250000000) (1637591517/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (574209547/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (767560377/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (458380257/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1405204059/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (160784857275136913/4096000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (160861354035530591247/4096000000000000000) := imul_nn (160784857275136913/4096000000000000) (160861354035530591247/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1630535/1048576) (1650361/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (801/512) (9913/1048576) (by norm_num) hx17
  have hc17r : (-31107077/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (157967427/10000000000) := cos_encl2 _ (801/512) (isub (-31107077/10000000000) (157967427/10000000000) (imul_nn (63428757/10000000000) (63431593/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-47267917/5000000000) (47267917/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (999875229/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1250049811/1250000000) := sin_encl2 _ (801/512) (iadd (999875229/1000000000) (1250049811/1250000000) (imul_nn (4999675979/5000000000) (499989941/500000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-149917/2500000000) (149917/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-31107077/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (157967427/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (999875229/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1250049811/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-7379419/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (37474039/10000000000) := imul_px (-7379419/10000000000) (37474039/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (464007769/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1186179101/5000000000) := imul_nn (464007769/2000000000) (1186179101/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (715917079/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (968818981/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1389209551/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3777562261/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (82014298630276981/2048000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8205331864906068781/204800000000000000) := imul_nn (82014298630276981/2048000000000000) (8205331864906068781/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (615225/262144) (620231/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2413/1024) (2503/262144) (by norm_num) hx18
  have hc18r : (-3570170057/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7005019819/10000000000) := cos_encl2 _ (2413/1024) (isub (-3570170057/5000000000) (-7005019819/10000000000) (imul_py (-7072841171/10000000000) (-3536259381/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-67498943/10000000000) (67498943/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1750359737/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (356841341/500000000) := sin_encl2 _ (2413/1024) (iadd (1750359737/2500000000) (356841341/500000000) (imul_nn (88362147/125000000) (883661751/1250000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-16883203/2500000000) (16883203/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-3570170057/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7005019819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1750359737/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (356841341/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-164541757/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1578189727/10000000000) := imul_px (-164541757/1000000000) (-1578189727/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (788691489/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1644607967/10000000000) := imul_nn (788691489/5000000000) (1644607967/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (609125373/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2297086197/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (27223763/62500000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1355542557/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-1130597113/10000000000) (-118018041/2000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (7543694093/1250000000) (18789951113/2500000000) hT hI18 (by norm_num)
  have e3 := icmul (-1480875813/500000000) (-14203707543/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (29601439371/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (46162299161/10000000000) := iadd (29601439371/10000000000) (46162299161/10000000000) (iadd (59218955631/10000000000) (74569714247/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16878840291/10000000000) (31841226321/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-266872441/1000000000) (-65932551/312500000) hM hI18 (by norm_num)
  have f3 := icmul (7098223401/2500000000) (14801471703/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-10614261483/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (6117057127/10000000000) := isub (-10614261483/10000000000) (6117057127/10000000000) (isub (18988681923/10000000000) (34509950731/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (764435649/10000000000) (809853961/10000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (21854610351/10000000000) (2849606523/1250000000) hT hi18 (by norm_num)
  have hY := iadd (11309523/5000000) (4721341229/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11404037277/5000000000) (-21865787843/10000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-202363871/2500000000) (-764044879/10000000000) hM hi18 (by norm_num)
  have hYI := isub (-881761187/400000000) (-21056332359/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1923969698549/10000000000) (-192206455469/1000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1082420349/5000000000) (2165870667/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (75834563371/2500000000) (63314670923/2000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (170739143/5000000000) (712401631/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (30367973177/1000000000) (158642878123/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-71275233/1000000000) (-68330587/2000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-316417589451/10000000000) (-151591595559/5000000000) hw hi18 (by norm_num)
  have hZI := isub (75617609697/2500000000) (79018984129/2500000000) g3 g4 (by norm_num)
  have hPR2 : (9602005491/5000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (363216917/100000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1314230801/10000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (9301193243/5000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (9602005491/5000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1314230801/10000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (65/128) (33/64) (56777/4096) (483267/2097152) (9602005491/5000000000) (1314230801/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (56777/4096) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56777/4096) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19677408735299568939/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (19677408735299568939/2048000000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3486307/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3407/1024) (2461/1048576) (by norm_num) hx2
  have hc2r : (-2458167169/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9823981539/10000000000) := cos_encl2 _ (3407/1024) (isub (-2458167169/2500000000) (-9823981539/10000000000) (imul_py (-9828338643/10000000000) (-2457077893/2500000000) pt51.1 hd2.1 (by norm_num)) (imul_nx (-4330033/10000000000) (4330033/10000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1867995091/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-455463983/2500000000) := sin_encl2 _ (3407/1024) (iadd (-1867995091/10000000000) (-455463983/2500000000) (imul_py (-1844928053/10000000000) (-184492297/1000000000) pt51.2 hd2.1 (by norm_num)) (imul_nx (-11533519/5000000000) (11533519/5000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2458167169/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9823981539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1867995091/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-455463983/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1728799811/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-858971753/1250000000) := imul_px (-1728799811/2500000000) (-858971753/1250000000) hp2 hc2 (by norm_num)
  have hi2 : (-131373879/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-637184741/5000000000) := imul_px (-131373879/1000000000) (-637184741/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (771200189/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (391028247/1250000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-131373879/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-637184741/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31187954956828182653/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (31187954956828182653/2048000000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2790981/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5459/2048) (4027/1048576) (by norm_num) hx3
  have hc3r : (-1113206289/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8870384341/10000000000) := cos_encl2 _ (5459/2048) (isub (-1113206289/1250000000) (-8870384341/10000000000) (imul_py (-88880501/100000000) (-8887984553/10000000000) pt52.1 hd3.1 (by norm_num)) (imul_px (-4400053/2500000000) (4400053/2500000000) pt52.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687719/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4616989679/10000000000) := sin_encl2 _ (5459/2048) (iadd (4548687719/10000000000) (4616989679/10000000000) (imul_nn (22914109/50000000) (2291427799/5000000000) pt52.2 hd3.1 (by norm_num)) (imul_nx (-34134081/10000000000) (34134081/10000000000) pt52.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1113206289/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8870384341/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687719/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4616989679/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5097739451/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5034156143/10000000000) := imul_px (-5097739451/10000000000) (-5034156143/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2581489521/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (105713607/400000000) := imul_nn (2581489521/10000000000) (105713607/400000000) hp3 hs3 (by norm_num)
  have hS3 : (-402587739/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1905930167/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1267750731/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1368470693/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39354817470625539183/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (39354817470625539183/2048000000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (384179/1048576) (394061/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (95/256) (4941/1048576) (by norm_num) hx4
  have hc4r : (9302121509/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9336400451/10000000000) := cos_encl2 _ (95/256) (isub (9302121509/10000000000) (9336400451/10000000000) (imul_nn (291225289/312500000) (1164914089/1250000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-17087739/10000000000) (17087739/10000000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (716479129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (458782883/1250000000) := sin_encl2 _ (95/256) (iadd (716479129/2000000000) (458782883/1250000000) (imul_nn (453288653/1250000000) (725269897/2000000000) pt53.2 hd4.1 (by norm_num)) (imul_px (-43913579/10000000000) (43913579/10000000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9302121509/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9336400451/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (716479129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (458782883/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2275698383/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (461791609/1000000000) := imul_nn (2275698383/5000000000) (461791609/1000000000) hp4 hc4 (by norm_num)
  have hi4 : (438203907/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1815364171/10000000000) := imul_nn (438203907/2500000000) (1815364171/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2538458071/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2711985923/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3020566359/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (198989679/625000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91379056354217922759/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (91379056354217922759/4096000000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (906961/262144) (909871/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7097/2048) (1455/262144) (by norm_num) hx5
  have hc5r : (-9498181557/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9462722433/10000000000) := cos_encl2 _ (7097/2048) (isub (-9498181557/10000000000) (-9462722433/10000000000) (imul_py (-2370131253/2500000000) (-4740189489/5000000000) pt54.1 hd5.1 (by norm_num)) (imul_nx (-3531309/2000000000) (3531309/2000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-808439897/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1564234733/5000000000) := sin_encl2 _ (7097/2048) (iadd (-808439897/2500000000) (-1564234733/5000000000) (imul_py (-795284757/2500000000) (-1590545013/5000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-657757/125000000) (657757/125000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9498181557/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9462722433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-808439897/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1564234733/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4194642347/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4126763249/10000000000) := imul_px (-4194642347/10000000000) (-4126763249/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-714055887/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-54573947/400000000) := imul_px (-714055887/5000000000) (-54573947/400000000) hp5 hs5 (by norm_num)
  have hS5 : (-414046069/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-707388663/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (318490917/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1819486189/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (101730727384308249017/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (101730727384308249017/4096000000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (392367/65536) (393169/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6137/1024) (401/65536) (by norm_num) hx6
  have hc6r : (1912940121/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799938011/5000000000) := cos_encl2 _ (6137/1024) (isub (1912940121/2000000000) (4799938011/5000000000) (imul_nn (9582198623/10000000000) (2395594501/2500000000) pt55.1 hd6.1 (by norm_num)) (imul_nx (-8749009/5000000000) (8749009/5000000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2918358237/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1400519941/5000000000) := sin_encl2 _ (6137/1024) (iadd (-2918358237/10000000000) (-1400519941/5000000000) (imul_py (-2859725827/10000000000) (-714918073/2500000000) pt55.2 hd6.1 (by norm_num)) (imul_px (-5863241/1000000000) (5863241/1000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1912940121/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799938011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2918358237/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1400519941/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3796968503/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3864655939/10000000000) := imul_nn (3796968503/10000000000) (3864655939/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-587426883/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1111949097/10000000000) := imul_px (-587426883/5000000000) (-1111949097/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2140784227/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2449878613/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (417600819/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (176884273/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110482940532860476483/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (110482940532860476483/4096000000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (241255/131072) (242969/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3783/2048) (857/131072) (by norm_num) hx7
  have hc7r : (-2791570551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2665706799/10000000000) := cos_encl2 _ (3783/2048) (isub (-2791570551/10000000000) (-2665706799/10000000000) (imul_py (-2728667839/10000000000) (-2728609511/10000000000) pt56.1 hd7.1 (by norm_num)) (imul_px (-7862839/1250000000) (7862839/1250000000) pt56.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2400617883/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9638359371/10000000000) := sin_encl2 _ (3783/2048) (iadd (2400617883/2500000000) (9638359371/10000000000) (imul_nn (962031263/1000000000) (9620518273/10000000000) pt56.2 hd7.1 (by norm_num)) (imul_nx (-8920549/5000000000) (8920549/5000000000) pt56.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2791570551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2665706799/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2400617883/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9638359371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1039195973/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-195473793/2000000000) := imul_px (-1039195973/10000000000) (-195473793/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1760350701/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (56062439/156250000) := imul_nn (1760350701/5000000000) (56062439/156250000) hp7 hs7 (by norm_num)
  have hS7 : (550794127/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (92031853/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3938302221/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1073883297/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118064452411902962077/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (118064452411902962077/4096000000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1935243/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3787/1024) (3701/524288) (by norm_num) hx8
  have hc8r : (-852759709/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8452792841/10000000000) := cos_encl2 _ (3787/1024) (isub (-852759709/1000000000) (-8452792841/10000000000) (imul_py (-132660949/156250000) (-1698017839/2000000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-18648177/5000000000) (18648177/5000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671689541/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5223379723/10000000000) := sin_encl2 _ (3787/1024) (iadd (-2671689541/5000000000) (-5223379723/10000000000) (imul_py (-5283445223/10000000000) (-2641656791/5000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-59933859/10000000000) (59933859/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-852759709/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8452792841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671689541/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5223379723/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-74159443/250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2892972291/10000000000) := imul_px (-74159443/250000000) (-2892972291/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1858727669/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-893852073/5000000000) := imul_px (-1858727669/10000000000) (-893852073/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-932394733/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1420462643/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (259946819/1250000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1253914521/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31187954956841354917/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (31187954956841354917/1024000000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5582873/1048576) (5598183/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10919/2048) (7655/1048576) (by norm_num) hx9
  have hc9r : (574385731/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862916081/10000000000) := cos_encl2 _ (10919/2048) (isub (574385731/1000000000) (5862916081/10000000000) (imul_nn (580330937/1000000000) (5803464021/10000000000) pt58.1 hd9.1 (by norm_num)) (imul_nx (-2972603/500000000) (2972603/500000000) pt58.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4093032377/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101112791/10000000000) := sin_encl2 _ (10919/2048) (iadd (-4093032377/5000000000) (-8101112791/10000000000) (imul_py (-8143697279/10000000000) (-4071740133/5000000000) pt58.2 hd9.1 (by norm_num)) (imul_px (-1694699/400000000) (1694699/400000000) pt58.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (574385731/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862916081/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4093032377/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101112791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (925000927/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (960522661/5000000000) := imul_nn (925000927/5000000000) (960522661/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2682249103/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2609235027/10000000000) := imul_px (-2682249103/10000000000) (-2609235027/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-3696903/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (500582679/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-602674551/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-20281197/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13073387382486980647/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (13073387382486980647/409600000000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (525881/1048576) (542151/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1043/2048) (8135/1048576) (by norm_num) hx10
  have hc10r : (8692883349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4384397589/5000000000) := cos_encl2 _ (1043/2048) (isub (8692883349/10000000000) (4384397589/5000000000) (imul_nn (4365353943/5000000000) (8730970641/10000000000) pt59.1 hd10.1 (by norm_num)) (imul_px (-37824537/10000000000) (37824537/10000000000) pt59.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1201895357/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (98864007/200000000) := sin_encl2 _ (1043/2048) (iadd (1201895357/2500000000) (98864007/200000000) (imul_nn (2437658763/5000000000) (1218866063/2500000000) pt59.2 hd10.1 (by norm_num)) (imul_px (-33868049/5000000000) (33868049/5000000000) pt59.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8692883349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4384397589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1201895357/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (98864007/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2651786997/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (170218837/625000000) := imul_nn (2651786997/10000000000) (170218837/625000000) hp10 hc10 (by norm_num)
  have hi10 : (1466565397/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1535309329/10000000000) := imul_nn (1466565397/10000000000) (1535309329/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (527399877/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3224084071/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (431945423/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (89618959/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68072649951809955109/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (68072649951809955109/2048000000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (119449/65536) (120487/65536) hx11r (by norm_num)
  have hd11 := dtrig _ (3749/2048) (519/65536) (by norm_num) hx11
  have hc11r : (-1322559817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-155747929/625000000) := cos_encl2 _ (3749/2048) (isub (-1322559817/5000000000) (-155747929/625000000) (imul_py (-1284291761/5000000000) (-40132859/156250000) pt60.1 hd11.1 (by norm_num)) (imul_px (-4783507/625000000) (4783507/625000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1928769227/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9684832021/10000000000) := sin_encl2 _ (3749/2048) (iadd (1928769227/2000000000) (9684832021/10000000000) (imul_nn (9664187549/10000000000) (9664490607/10000000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-10170707/5000000000) (10170707/5000000000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1322559817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-155747929/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1928769227/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9684832021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-782732331/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-723725621/10000000000) := imul_px (-782732331/10000000000) (-723725621/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2800799093/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2865893491/10000000000) := imul_nn (2800799093/10000000000) (2865893491/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (927133527/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (50007169/200000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3664689939/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (859959367/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141085544854960075951/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (141085544854960075951/4096000000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3175909/1048576) (3193371/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1555/512) (8731/1048576) (by norm_num) hx12
  have hc12r : (-9954149873/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968218541/5000000000) := cos_encl2 _ (1555/512) (isub (-9954149873/10000000000) (-4968218541/5000000000) (imul_py (-9945465861/10000000000) (-4972560547/5000000000) pt61.1 hd12.1 (by norm_num)) (imul_px (-2171003/2500000000) (2171003/2500000000) pt61.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (960085413/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (562872009/5000000000) := sin_encl2 _ (1555/512) (iadd (960085413/10000000000) (562872009/5000000000) (imul_nn (521448319/5000000000) (1042932793/10000000000) pt61.2 hd12.1 (by norm_num)) (imul_nx (-3312449/400000000) (3312449/400000000) pt61.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954149873/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4968218541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (960085413/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (562872009/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2818270297/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1379582227/5000000000) := imul_px (-2818270297/10000000000) (-1379582227/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (33324741/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (159363229/5000000000) := imul_nn (33324741/1250000000) (159363229/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-964003243/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-64701501/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3931287867/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4618523293/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (145630129668540429423/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (145630129668540429423/4096000000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2169661/524288) (2178755/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8493/2048) (4547/524288) (by norm_num) hx13
  have hc13r : (-5430903341/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1321060753/2500000000) := cos_encl2 _ (8493/2048) (isub (-5430903341/10000000000) (-1321060753/2500000000) (imul_py (-5357673923/10000000000) (-535747243/1000000000) pt62.1 hd13.1 (by norm_num)) (imul_nx (-36614709/5000000000) (36614709/5000000000) pt62.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8490121783/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8396873083/10000000000) := sin_encl2 _ (8493/2048) (iadd (-8490121783/10000000000) (-8396873083/10000000000) (imul_py (-527728513/625000000) (-4221669329/5000000000) pt62.2 hd13.1 (by norm_num)) (imul_nx (-1858623/400000000) (1858623/400000000) pt62.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5430903341/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1321060753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8490121783/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8396873083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-295275873/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-352002291/2500000000) := imul_px (-295275873/2000000000) (-352002291/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-288502663/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1118691383/5000000000) := imul_px (-288502663/1250000000) (-1118691383/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-152523913/625000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-26043987/156250000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1623266563/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2381140527/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1872971975043903083/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (1872971975043903083/51200000000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5416475/1048576) (5434853/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10597/2048) (9189/1048576) (by norm_num) hx14
  have hc14r : (4378123673/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2267596159/5000000000) := cos_encl2 _ (10597/2048) (isub (4378123673/10000000000) (2267596159/5000000000) (imul_nn (445657243/1000000000) (4456743561/10000000000) pt63.1 hd14.1 (by norm_num)) (imul_nx (-78448757/10000000000) (78448757/10000000000) pt63.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8991007407/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2228137997/2500000000) := sin_encl2 _ (10597/2048) (iadd (-8991007407/10000000000) (-2228137997/2500000000) (imul_py (-4475975783/5000000000) (-8951607829/10000000000) pt63.2 hd14.1 (by norm_num)) (imul_px (-39055841/10000000000) (39055841/10000000000) pt63.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4378123673/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2267596159/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8991007407/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2228137997/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1122833999/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1187347369/10000000000) := imul_nn (1122833999/10000000000) (1187347369/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-73559787/312500000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-285719327/1250000000) := imul_px (-73559787/312500000) (-285719327/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-1317548609/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-479467799/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-730646621/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (95385911/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (153754966267926863567/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (153754966267926863567/4096000000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6419281/1048576) (6438063/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3139/512) (9391/1048576) (by norm_num) hx15
  have hc15r : (9870222257/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4948898877/5000000000) := cos_encl2 _ (3139/512) (isub (9870222257/10000000000) (4948898877/5000000000) (imul_nn (2470952951/2500000000) (9884208207/10000000000) pt64.1 hd15.1 (by norm_num)) (imul_nx (-13589547/10000000000) (13589547/10000000000) pt64.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-100368621/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1428792023/10000000000) := sin_encl2 _ (3139/512) (iadd (-100368621/625000000) (-1428792023/10000000000) (imul_py (-1517375407/10000000000) (-189664319/1250000000) pt64.2 hd15.1 (by norm_num)) (imul_px (-88522529/10000000000) (88522529/10000000000) pt64.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9870222257/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4948898877/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-100368621/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1428792023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2442894151/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2502101797/10000000000) := imul_nn (2442894151/10000000000) (2502101797/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-6343141/156250000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-353628073/10000000000) := imul_px (-6343141/156250000) (-353628073/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (562672771/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1011316999/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-227321529/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-129121081/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (78709634941277366117/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9843383111134959969/256000000000000000) := imul_nn (78709634941277366117/2048000000000000000) (9843383111134959969/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (48059/65536) (49285/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (1521/2048) (613/65536) (by norm_num) hx16
  have hc16r : (3651519699/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (928733969/1250000000) := cos_encl2 _ (1521/2048) (isub (3651519699/5000000000) (928733969/1250000000) (imul_nn (7366294447/10000000000) (7366616703/10000000000) pt65.1 hd16.1 (by norm_num)) (imul_px (-63255049/10000000000) (63255049/10000000000) pt65.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (334670713/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3415759711/5000000000) := sin_encl2 _ (1521/2048) (iadd (334670713/500000000) (3415759711/5000000000) (imul_nn (1690579731/2500000000) (3381307379/5000000000) pt65.2 hd16.1 (by norm_num)) (imul_px (-8613083/1250000000) (8613083/1250000000) pt65.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3651519699/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (928733969/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (334670713/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3415759711/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1748352633/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1817667243/10000000000) := imul_nn (1748352633/10000000000) (1817667243/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1602407957/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1671284443/10000000000) := imul_nn (1602407957/10000000000) (1671284443/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (114947927/400000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3840301241/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (58225039/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1413042281/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40215338508856601363/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40234462698955033311/1024000000000000000) := imul_nn (40215338508856601363/1024000000000000000) (40234462698955033311/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1650093/1048576) (1669715/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1621/1024) (9811/1048576) (by norm_num) hx17
  have hc17r : (-43133967/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1784279/625000000) := cos_encl2 _ (1621/1024) (isub (-43133967/2000000000) (-1784279/625000000) (imul_py (-122111823/10000000000) (-30526619/2500000000) pt66.1 hd17.1 (by norm_num)) (imul_px (-23389503/2500000000) (23389503/2500000000) pt66.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9997674179/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500099237/2500000000) := sin_encl2 _ (1621/1024) (iadd (9997674179/10000000000) (2500099237/2500000000) (imul_nn (9998816719/10000000000) (1249906801/1250000000) pt66.2 hd17.1 (by norm_num)) (imul_nx (-57127/500000000) (57127/500000000) pt66.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-43133967/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1784279/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9997674179/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2500099237/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-12790643/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-6624181/10000000000) := imul_px (-12790643/2500000000) (-6624181/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2319788687/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2372357837/10000000000) := imul_nn (2319788687/10000000000) (2372357837/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2822535603/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (191683853/500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2785588999/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (1892700059/5000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20513329662252141631/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2052308466694807453/51200000000000000) := imul_nn (20513329662252141631/512000000000000000) (2052308466694807453/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1240429/524288) (1250451/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (4865/2048) (5011/524288) (by norm_num) hx18
  have hc18r : (-7272437869/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7139574967/10000000000) := cos_encl2 _ (4865/2048) (isub (-7272437869/10000000000) (-7139574967/10000000000) (imul_py (-720617099/1000000000) (-3602920923/5000000000) pt67.1 hd18.1 (by norm_num)) (imul_px (-66266879/10000000000) (66266879/10000000000) pt67.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6864141233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7002207103/10000000000) := sin_encl2 _ (4865/2048) (iadd (6864141233/10000000000) (7002207103/10000000000) (imul_nn (6933015827/10000000000) (6933332509/10000000000) pt67.2 hd18.1 (by norm_num)) (imul_nx (-34437297/5000000000) (34437297/5000000000) pt67.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7272437869/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7139574967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6864141233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7002207103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-418964533/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-160850421/1000000000) := imul_px (-418964533/2500000000) (-160850421/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (1546450611/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (322717249/2000000000) := imul_nn (1546450611/10000000000) (322717249/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (1146677471/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (44503457/200000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (433203961/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5398986363/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp69 rp70 h1 h2
  have hx19r : (167176411920079536723/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5226747242894417317/128000000000000000) := imul_nn (167176411920079536723/4096000000000000000) (5226747242894417317/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1633231/524288) (1643569/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (25/8) (5169/524288) (by norm_num) hx19
  have hc19r : (-500012963/500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-99965017/100000000) := cos_encl2 _ (25/8) (isub (-500012963/500000000) (-99965017/100000000) (imul_py (-9998623451/10000000000) (-9998137509/10000000000) pt68.1 hd19.1 (by norm_num)) (imul_px (-1635809/10000000000) (1635809/10000000000) pt68.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (33666789/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (264496203/10000000000) := sin_encl2 _ (25/8) (iadd (33666789/5000000000) (264496203/10000000000) (imul_nn (82955429/5000000000) (165918923/10000000000) pt68.2 hd19.1 (by norm_num)) (imul_nx (-154027/15625000) (154027/15625000) pt68.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-500012963/500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-99965017/100000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (33666789/5000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (264496203/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-140127857/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2190233507/10000000000) := imul_px (-140127857/625000000) (-2190233507/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (7376393/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (59299721/10000000000) := imul_nn (7376393/5000000000) (59299721/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1095368241/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (34939343/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1086698099/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1364571521/2500000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-4299177/2500000000) (539126557/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (1506334423/250000000) (75696406913/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-2662429283/625000000) (-41614436633/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (4409327921/2500000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (34621096837/10000000000) := iadd (4409327921/2500000000) (34621096837/10000000000) (iadd (15059045053/2500000000) (7623553347/1000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-3797686619/2500000000) (484544541/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1343250091/5000000000) (-1052738783/5000000000) hM hI19 (by norm_num)
  have f3 := icmul (140151467/5000000000) (1126694699/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-14211963609/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (2890741789/10000000000) := isub (-14211963609/10000000000) (2890741789/10000000000) (isub (-1308526891/1000000000) (3171044723/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (530447177/5000000000) (551753437/5000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (204496809/10000000000) (41118913/500000000) hT hi19 (by norm_num)
  have hY := iadd (1265391163/10000000000) (962942567/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3109305777/1000000000) (-6072016007/2000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-14593291/5000000000) (-178647/250000000) hM hi19 (by norm_num)
  have hYI := isub (-3108591189/1000000000) (-30330893453/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-962898793221/5000000000) (-1923891573547/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1082935333/5000000000) (433380127/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (421377178821/10000000000) (431772622087/10000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (1597631/5000000000) (25699321/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (421380374083/10000000000) (1686712193/39062500) g1 g2 (by norm_num)
  have g3 := imul_px (-121457257/1250000000) (-379501/8000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-5709962979/5000000000) (-2838276067/10000000000) hw hi19 (by norm_num)
  have hZI := isub (1866618011/10000000000) (2736387427/2500000000) g3 g4 (by norm_num)
  have hPR2 : (4630632163/2500000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (35882253543/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (480835019/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (18481704531/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (4630632163/2500000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (480835019/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (65/128) (33/64) (14201/1024) (3761431/16777216) (4630632163/2500000000) (480835019/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp72 rp73 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt71.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt71.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6894587983/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1711481913/2500000000) := imul_px (-6894587983/10000000000) (-1711481913/2500000000) hp2 hc2 (by norm_num)
  have hi2 : (-622805179/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1174441531/10000000000) := imul_px (-622805179/5000000000) (-1174441531/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3105412017/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (788518087/2500000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-622805179/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1174441531/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp75 rp76 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt74.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt74.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt74.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt74.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-200654241/400000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-986745299/2000000000) := imul_px (-200654241/400000000) (-986745299/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2631732143/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2728672961/10000000000) := imul_nn (2631732143/10000000000) (2728672961/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-238868001/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1779654147/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (277224357/2000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (155423143/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp78 rp79 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt77.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt77.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt77.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt77.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (906816349/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4614991823/10000000000) := imul_nn (906816349/2000000000) (4614991823/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (804232891/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1712385747/10000000000) := imul_nn (804232891/5000000000) (1712385747/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2623137737/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (708834419/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2994587567/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3266617177/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp81 rp82 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt80.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt80.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt80.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt80.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2091973329/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4104460717/10000000000) := imul_px (-2091973329/5000000000) (-4104460717/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1320432563/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-243141233/2000000000) := imul_px (-1320432563/10000000000) (-243141233/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1560808921/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1269123041/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (418538751/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (512727753/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp84 rp85 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt83.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt83.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt83.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt83.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (185062309/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3783297009/10000000000) := imul_nn (185062309/500000000) (3783297009/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-129273017/1000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-37078543/312500000) := imul_px (-129273017/1000000000) (-37078543/312500000) hp6 hs6 (by norm_num)
  have hS6 : (2140437259/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (157135873/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (190712417/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (216099409/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp86 rp87 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt27.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt27.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt27.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt27.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-116508533/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-827739619/10000000000) := imul_px (-116508533/1250000000) (-827739619/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (698504097/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3569131437/10000000000) := imul_nn (698504097/2000000000) (3569131437/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (241673799/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1686434349/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3873945319/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4433529073/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp89 rp90 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt88.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt88.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt88.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt88.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2989517823/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-14473023/50000000) := imul_px (-2989517823/10000000000) (-14473023/50000000) hp8 hc8 (by norm_num)
  have hi8 : (-437226469/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-819942083/5000000000) := imul_px (-437226469/2500000000) (-819942083/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-445287207/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1208170251/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2125039443/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2793644907/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp92 rp93 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt91.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt91.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt91.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt91.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (852112767/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1812531971/10000000000) := imul_nn (852112767/5000000000) (1812531971/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-542937379/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1308620163/5000000000) := imul_px (-542937379/2000000000) (-1308620163/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-38461647/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (15109043/250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-147411863/2500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (176404581/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt94.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt94.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt94.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt94.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (331081921/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1369582399/5000000000) := imul_nn (331081921/1250000000) (1369582399/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (32983503/250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (8913217/62500000) := imul_nn (32983503/250000000) (8913217/62500000) hp10 hs10 (by norm_num)
  have hS10 : (1285866037/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1671763259/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (182423167/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1602519301/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp98 rp99 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt97.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt97.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt97.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt97.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-679351763/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-578453553/10000000000) := imul_px (-679351763/10000000000) (-578453553/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1385637283/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (355519829/1250000000) := imul_nn (1385637283/5000000000) (355519829/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (1892380311/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (553014593/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1750483617/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4446677933/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp101 rp102 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt100.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt100.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt100.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt100.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2754100101/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2687790441/10000000000) := imul_px (-2754100101/10000000000) (-2687790441/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (280381/8000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (44779833/1000000000) := imul_nn (280381/8000000) (44779833/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-86171979/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (19320631/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (962860871/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4894476263/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp104 rp105 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (18177796096323265113/512000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (540201/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4203/1024) (2217/131072) (by norm_num) hx13
  have hc13r : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348235267/625000000) := cos_encl2 _ (4203/1024) (isub (-1170052963/2000000000) (-348235267/625000000) (imul_py (-713927881/1250000000) (-5710606039/10000000000) pt103.1 hd13.1 (by norm_num)) (imul_nx (-138841767/10000000000) (138841767/10000000000) pt103.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8110731309/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8305115741/10000000000) (-8110731309/10000000000) (imul_py (-8208510631/10000000000) (-8207336419/10000000000) pt103.2 hd13.1 (by norm_num)) (imul_nx (-9660511/1000000000) (9660511/1000000000) pt103.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-348235267/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8110731309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-19485373/125000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-9094793/62500000) := imul_px (-19485373/125000000) (-9094793/62500000) hp13 hc13 (by norm_num)
  have hi13 : (-1106468053/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1059131991/5000000000) := imul_px (-1106468053/5000000000) (-1059131991/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-242054963/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-344471089/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (819253689/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2776212281/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp107 rp108 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (74883251727858313/2048000000000000) := imul_nn (233787491187208573/6400000000000000) (74883251727858313/2048000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670219/131072) (674805/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (2293/131072) (by norm_num) hx14
  have hc14r : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4223479657/10000000000) := cos_encl2 _ (2627/512) (isub (487895591/1250000000) (4223479657/10000000000) (imul_nn (1015752819/2500000000) (4063633109/10000000000) pt106.1 hd14.1 (by norm_num)) (imul_nx (-39961637/2500000000) (39961637/2500000000) pt106.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-566539227/625000000) := sin_encl2 _ (2627/512) (iadd (-9208205863/10000000000) (-566539227/625000000) (imul_py (-1827423169/2000000000) (-182714353/200000000) pt106.2 hd14.1 (by norm_num)) (imul_px (-35545009/5000000000) (35545009/5000000000) pt106.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4223479657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-566539227/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (980596267/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (541587267/5000000000) := imul_nn (980596267/10000000000) (541587267/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-590395533/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1138658069/5000000000) := imul_px (-590395533/2500000000) (-1138658069/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1439953363/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-147354911/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-361537377/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (498896143/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp110 rp111 h1 h2
  have hx15r : (19191951775204707577/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2401278889259393/64000000000000) := imul_nn (19191951775204707577/512000000000000000) (2401278889259393/64000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6363127/1048576) (6401033/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (18953/1048576) (by norm_num) hx15
  have hc15r : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2460596843/2500000000) := cos_encl2 _ (12465/2048) (isub (9770114897/10000000000) (2460596843/2500000000) (imul_nn (980545013/1000000000) (9807052139/10000000000) pt109.1 hd15.1 (by norm_num)) (imul_nx (-35335233/10000000000) (35335233/10000000000) pt109.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-222167803/1250000000) := sin_encl2 _ (12465/2048) (iadd (-2132186493/10000000000) (-222167803/1250000000) (imul_py (-195492413/1000000000) (-1954604787/10000000000) pt109.2 hd15.1 (by norm_num)) (imul_px (-177262363/10000000000) (177262363/10000000000) pt109.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2460596843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-222167803/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2367495417/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2436007911/10000000000) := imul_nn (2367495417/10000000000) (2436007911/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-65964981/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-43068583/1000000000) := imul_px (-65964981/1250000000) (-43068583/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (463771027/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2141298089/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-625397301/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (68210313/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp113 rp114 h1 h2
  have hx16r : (9824668137253336627/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (157344409987158363/4096000000000000) := imul_nn (9824668137253336627/256000000000000000) (157344409987158363/4096000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (177863/262144) (187449/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1427/2048) (4793/262144) (by norm_num) hx16
  have hc16r : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311459181/400000000) := cos_encl2 _ (1427/2048) (isub (3775262333/5000000000) (311459181/400000000) (imul_nn (1916965287/2500000000) (7669143043/10000000000) pt112.1 hd16.1 (by norm_num)) (imul_px (-58668241/5000000000) (58668241/5000000000) pt112.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6557716643/10000000000) := sin_encl2 _ (1427/2048) (iadd (6276201131/10000000000) (6557716643/10000000000) (imul_nn (3208211273/5000000000) (1604373807/2500000000) pt112.2 hd16.1 (by norm_num)) (imul_px (-28044283/2000000000) (28044283/2000000000) pt112.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (311459181/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6557716643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1768867537/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (466022713/2500000000) := imul_nn (1768867537/10000000000) (466022713/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (1470330729/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (156992381/1000000000) := imul_nn (1470330729/10000000000) (156992381/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (2696409591/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (4005388941/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (219536127/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1638134123/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp116 rp117 h1 h2
  have hx17r : (5019745742329935253/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (643139429100964197/16384000000000000) := imul_nn (5019745742329935253/128000000000000000) (643139429100964197/16384000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (397739/262144) (407637/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1573/1024) (4949/262144) (by norm_num) hx17
  have hc17r : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (53524169/1000000000) := cos_encl2 _ (1573/1024) (isub (15782801/1000000000) (53524169/1000000000) (imul_nn (346503969/10000000000) (346565731/10000000000) pt115.1 hd17.1 (by norm_num)) (imul_px (-188675959/10000000000) (188675959/10000000000) pt115.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000535599/10000000000) := sin_encl2 _ (1573/1024) (iadd (9985669011/10000000000) (10000535599/10000000000) (imul_nn (2498052951/2500000000) (4996996403/5000000000) pt115.2 hd17.1 (by norm_num)) (imul_px (-6542793/10000000000) (6542793/10000000000) pt115.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (53524169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (10000535599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (4477449/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (124193807/10000000000) := imul_nn (4477449/1250000000) (124193807/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (226628081/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (580113903/2500000000) := imul_nn (226628081/1000000000) (580113903/2500000000) hp17 hs17 (by norm_num)
  have hS17 : (2732229183/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1032395687/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2485816937/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (791717947/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp119 rp120 h1 h2
  have hx18r : (2560508081025431561/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (32805719452131631/819200000000000) := imul_nn (2560508081025431561/64000000000000000) (32805719452131631/819200000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (151311/65536) (153841/65536) hx18r (by norm_num)
  have hd18 := dtrig _ (149/64) (1265/65536) (by norm_num) hx18
  have hc18r : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53826257/80000000) := cos_encl2 _ (149/64) (isub (-7010092399/10000000000) (-53826257/80000000) (imul_py (-1373965431/2000000000) (-6868547369/10000000000) pt118.1 hd18.1 (by norm_num)) (imul_px (-35066311/2500000000) (35066311/2500000000) pt118.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (14798683/20000000) := sin_encl2 _ (149/64) (iadd (7132779907/10000000000) (14798683/20000000) (imul_nn (45408649/62500000) (7266737567/10000000000) pt118.2 hd18.1 (by norm_num)) (imul_nx (-132603933/10000000000) (132603933/10000000000) pt118.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-53826257/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (14798683/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-19741683/125000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1481996447/10000000000) := imul_px (-19741683/125000000) (-1481996447/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1571092633/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1667030287/10000000000) := imul_nn (1571092633/10000000000) (1667030287/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1152894543/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2647586301/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (405690957/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2812810011/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp122 rp123 h1 h2
  have hx19r : (20867239045345891413/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (83548456033873159/2048000000000000) := imul_nn (20867239045345891413/512000000000000000) (83548456033873159/2048000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3205717/1048576) (3246507/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (6301/2048) (20395/1048576) (by norm_num) hx19
  have hc19r : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2491104519/2500000000) := cos_encl2 _ (6301/2048) (isub (-1951474/1953125) (-2491104519/2500000000) (imul_py (-498946313/500000000) (-1247129837/1250000000) pt121.1 hd19.1 (by norm_num)) (imul_px (-631031/500000000) (631031/500000000) pt121.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (33718431/400000000) := sin_encl2 _ (6301/2048) (iadd (454654059/10000000000) (33718431/400000000) (imul_nn (10136657/156250000) (324434393/5000000000) pt121.2 hd19.1 (by norm_num)) (imul_nx (-194091989/10000000000) (194091989/10000000000) pt121.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2491104519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (33718431/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-547287721/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1066777981/5000000000) := imul_px (-547287721/2500000000) (-1066777981/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (155759/16000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (46173239/2500000000) := imul_nn (155759/16000000) (46173239/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-1036256341/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (514030339/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (830851789/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2905156489/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp125 rp126 h1 h2
  have hx20r : (21230754622670458263/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (680031226096959349/16384000000000000) := imul_nn (21230754622670458263/512000000000000000) (680031226096959349/16384000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (3950197/1048576) (3991947/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (1939/512) (20875/1048576) (by norm_num) hx20
  have hc20r : (-4053829281/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3933269347/5000000000) := cos_encl2 _ (1939/512) (isub (-4053829281/5000000000) (-3933269347/5000000000) (imul_py (-3993945041/5000000000) (-3993153587/5000000000) pt124.1 hd20.1 (by norm_num)) (imul_nx (-748553/62500000) (748553/62500000) pt124.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-617513523/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2927949/5000000) := sin_encl2 _ (1939/512) (iadd (-617513523/1000000000) (-2927949/5000000) (imul_py (-3008056351/5000000000) (-375932533/625000000) pt124.2 hd20.1 (by norm_num)) (imul_nx (-2484727/156250000) (2484727/156250000) pt124.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4053829281/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3933269347/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-617513523/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2927949/5000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1730024097/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-819870847/5000000000) := imul_px (-1730024097/10000000000) (-819870847/5000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1317659429/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-122063343/1000000000) := imul_px (-1317659429/10000000000) (-122063343/1000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1383140219/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-225142271/2000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (709149879/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1147419887/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp128 rp129 h1 h2
  have hx21r : (21576530516139222847/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (4319416208521379/102400000000000) := imul_nn (21576530516139222847/512000000000000000) (4319416208521379/102400000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4657889/1048576) (4700447/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9139/2048) (21279/1048576) (by norm_num) hx21
  have hc21r : (-667633617/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2276776361/10000000000) := cos_encl2 _ (9139/2048) (isub (-667633617/2500000000) (-2276776361/10000000000) (imul_py (-1236955057/5000000000) (-494680143/2000000000) pt127.1 hd21.1 (by norm_num)) (imul_nx (-98312177/5000000000) (98312177/5000000000) pt127.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-243484023/250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818479281/5000000000) := sin_encl2 _ (9139/2048) (iadd (-243484023/250000000) (-4818479281/5000000000) (imul_py (-4844578639/5000000000) (-2421790551/2500000000) pt127.2 hd21.1 (by norm_num)) (imul_nx (-25101821/5000000000) (25101821/5000000000) pt127.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-667633617/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2276776361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-243484023/250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4818479281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-69460699/1250000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-231308109/5000000000) := imul_px (-69460699/1250000000) (-231308109/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1013284531/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-195812527/1000000000) := imul_px (-1013284531/5000000000) (-195812527/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-332196603/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1588327573/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (405015227/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1315777139/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1663471/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1704133/8388608) := rpow_mid 22 (by norm_num) rp131 rp132 h1 h2
  have hx22r : (21906217866943702451/512000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (701666636912541351/16384000000000000) := imul_nn (21906217866943702451/512000000000000000) (701666636912541351/16384000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5333545/1048576) (5376471/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (10459/2048) (21463/1048576) (by norm_num) hx22
  have hc22r : (3654111697/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1008209911/2500000000) := cos_encl2 _ (10459/2048) (isub (3654111697/10000000000) (1008209911/2500000000) (imul_nn (1921536527/5000000000) (3843878287/10000000000) pt130.1 hd22.1 (by norm_num)) (imul_nx (-188961357/10000000000) (188961357/10000000000) pt130.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-931039629/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1830220783/2000000000) := sin_encl2 _ (10459/2048) (iadd (-931039629/1000000000) (-1830220783/2000000000) (imul_py (-2307929263/2500000000) (-9229783153/10000000000) pt130.2 hd22.1 (by norm_num)) (imul_px (-39339619/5000000000) (39339619/5000000000) pt130.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3654111697/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1008209911/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-931039629/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1830220783/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (2264421/31250000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (819265261/10000000000) := imul_nn (2264421/31250000) (819265261/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-945696447/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1814674851/10000000000) := imul_px (-945696447/5000000000) (-1814674851/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-259735131/1000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-96132789/1250000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-27034061/250000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (816879427/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3250425/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (832759/4194304) := rpow_mid 23 (by norm_num) rp134 rp135 h1 h2
  have hx23r : (11110623754141597961/256000000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (711757187016120669/16384000000000000) := imul_nn (11110623754141597961/256000000000000000) (711757187016120669/16384000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (2989363/524288) (3011277/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (1465/256) (10957/524288) (by norm_num) hx23
  have hc23r : (1671356943/2000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (8580844951/10000000000) := cos_encl2 _ (1465/256) (isub (1671356943/2000000000) (8580844951/10000000000) (imul_nn (423394501/500000000) (4234869823/5000000000) pt133.1 hd23.1 (by norm_num)) (imul_nx (-22221061/2000000000) (22221061/2000000000) pt133.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-686668907/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2569087579/5000000000) := sin_encl2 _ (1465/256) (iadd (-686668907/1250000000) (-2569087579/5000000000) (imul_py (-53163437/100000000) (-2657591357/5000000000) pt133.2 hd23.1 (by norm_num)) (imul_px (-44251889/2500000000) (44251889/2500000000) pt133.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1671356943/2000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (8580844951/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-686668907/1250000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2569087579/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1619047043/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (53240179/312500000) := imul_nn (1619047043/10000000000) (53240179/312500000) hp23 hc23 (by norm_num)
  have hi23 : (-1090678621/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-995472251/10000000000) := imul_px (-1090678621/10000000000) (-995472251/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-978304267/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (116827927/1250000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-2172041061/10000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-22324103/1250000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_nx (-226354109/5000000000) (47386613/1000000000) hM hS23 (by norm_num)
  have e2 := imul_px (-15046793239/5000000000) (-2472045593/10000000000) hT hI23 (by norm_num)
  have e3 := icmul (37238081989/10000000000) (1224524117/312500000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (6691787293/10000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (37186592281/10000000000) := iadd (6691787293/10000000000) (37186592281/10000000000) (iadd (-3818286837/1250000000) (-1998179463/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-847149157/625000000) (517967567/400000000) hT hS23 (by norm_num)
  have f2 := imul_nx (42555321/5000000000) (1052082389/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-25085608283/10000000000) (-22895861773/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (1036174109/1250000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (1185927713/312500000) := isub (1036174109/1250000000) (1185927713/312500000) (isub (-14606468901/10000000000) (12864078533/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-33008911/400000000) (-385788553/5000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-944458187/625000000) (-13779124693/10000000000) hT hi23 (by norm_num)
  have hY := iadd (-15936553767/10000000000) (-14550701799/10000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (224105203/100000000) (23604532487/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (59300593/1250000000) (264148729/5000000000) hM hi23 (by norm_num)
  have hYI := isub (10941111421/5000000000) (23130127743/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-961070119143/5000000000) (-1918410682677/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4325561523/10000000000) (1298904419/2000000000) hT h2s (by norm_num)
  have g1 := imul_py (-327472289119/10000000000) (-606640067/19531250) hw hr23 (by norm_num)
  have g2 := imul_px (-708343641/10000000000) (-215298823/5000000000) hwi hi23 (by norm_num)
  have hZ := iadd (-8204515819/250000000) (-6220606239/200000000) g1 g2 (by norm_num)
  have g3 := imul_nn (700328759/10000000000) (1106462461/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (95486230031/5000000000) (209643726447/10000000000) hw hi23 (by norm_num)
  have hZI := isub (-26117924711/1250000000) (-189865997601/10000000000) g3 g4 (by norm_num)
  have hPR2 : (1597259741/1250000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (8805589549/2000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-504089037/1250000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (13160327557/5000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1597259741/1250000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 23 σ t (33/64) (67/128) (28375/2048) (832759/4194304) (1597259741/1250000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp136 rp137 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt71.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt71.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt71.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt71.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6857352903/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6808955771/10000000000) := imul_px (-6857352903/10000000000) (-6808955771/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-309720821/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1168098883/10000000000) := imul_px (-309720821/2500000000) (-1168098883/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3142647097/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3191044229/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-309720821/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1168098883/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp138 rp139 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt74.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt74.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt74.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt74.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4973485483/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4891561877/10000000000) := imul_px (-4973485483/10000000000) (-4891561877/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2609240831/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2705353307/10000000000) := imul_nn (2609240831/10000000000) (2705353307/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-915419193/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-106282353/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1370357547/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (192156803/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp140 rp141 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt77.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt77.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt77.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt77.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4485240763/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4565279041/10000000000) := imul_nn (4485240763/10000000000) (4565279041/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (19889243/125000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (338787979/2000000000) := imul_nn (19889243/125000000) (338787979/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2654402377/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2864761393/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2961496987/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3231194319/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp142 rp143 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt80.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt80.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt80.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt80.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4131668147/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4053175167/10000000000) := imul_px (-4131668147/10000000000) (-4053175167/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1303933727/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1200515823/10000000000) := imul_px (-1303933727/10000000000) (-1200515823/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-147726577/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-594206887/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (82878163/500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (63458703/312500000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp144 rp145 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt83.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt83.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt83.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt83.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1824898451/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (373070661/1000000000) := imul_nn (1824898451/5000000000) (373070661/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-637380171/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1170020213/10000000000) := imul_px (-637380171/5000000000) (-1170020213/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (543132783/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (635573209/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (191401459/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (860658283/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp146 rp147 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt27.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt27.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt27.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt27.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-229501407/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-815251141/10000000000) := imul_px (-229501407/2500000000) (-815251141/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (687965453/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1757640977/5000000000) := imul_nn (687965453/2000000000) (1757640977/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (19601961/156250000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (345408339/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3822630183/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4375940237/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp148 rp149 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt88.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt88.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt88.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt88.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2941343603/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1423979891/5000000000) := imul_px (-2941343603/10000000000) (-1423979891/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-344144669/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-100841151/625000000) := imul_px (-344144669/2000000000) (-100841151/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-1686818099/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1120918087/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1050953419/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2762481821/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp150 rp151 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt91.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt91.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt91.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt91.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (167522061/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1781683839/10000000000) := imul_nn (167522061/1000000000) (1781683839/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-333560583/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2572696423/10000000000) := imul_px (-333560583/1250000000) (-2572696423/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-11597489/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (82595719/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-283288913/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (94892699/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp152 rp153 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt94.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt94.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt94.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt94.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2601434533/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2690330763/10000000000) := imul_nn (2601434533/10000000000) (2690330763/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (647909311/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (17508623/125000000) := imul_nn (647909311/5000000000) (17508623/125000000) hp10 hs10 (by norm_num)
  have hS10 : (647459261/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (670219303/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (182310199/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (795237619/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp154 rp155 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt97.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt97.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt97.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt97.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-333371751/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-567717959/10000000000) := imul_px (-333371751/5000000000) (-567717959/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2719842123/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (279137317/1000000000) := imul_nn (2719842123/10000000000) (279137317/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (961546771/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (695844639/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3449082919/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (547731051/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp156 rp157 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt100.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt100.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt100.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt100.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1350574793/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-659028677/2500000000) := imul_px (-1350574793/5000000000) (-659028677/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (171868979/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (439188929/10000000000) := imul_nn (171868979/5000000000) (439188929/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-194514011/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (18407981/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3792820877/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4821037337/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp158 rp159 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (18177796096323265113/512000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (540201/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4203/1024) (2217/131072) (by norm_num) hx13
  have hc13r : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348235267/625000000) := cos_encl2 _ (4203/1024) (isub (-1170052963/2000000000) (-348235267/625000000) (imul_py (-713927881/1250000000) (-5710606039/10000000000) pt103.1 hd13.1 (by norm_num)) (imul_nx (-138841767/10000000000) (138841767/10000000000) pt103.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8110731309/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8305115741/10000000000) (-8110731309/10000000000) (imul_py (-8208510631/10000000000) (-8207336419/10000000000) pt103.2 hd13.1 (by norm_num)) (imul_nx (-9660511/1000000000) (9660511/1000000000) pt103.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-348235267/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8110731309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-190988009/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-178287187/1250000000) := imul_px (-190988009/1250000000) (-178287187/1250000000) hp13 hc13 (by norm_num)
  have hi13 : (-271129183/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-415247853/2000000000) := imul_px (-271129183/1250000000) (-415247853/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-576490029/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-79939603/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1623787413/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (343099759/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp160 rp161 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (74883251727858313/2048000000000000) := imul_nn (233787491187208573/6400000000000000) (74883251727858313/2048000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670219/131072) (674805/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (2293/131072) (by norm_num) hx14
  have hc14r : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4223479657/10000000000) := cos_encl2 _ (2627/512) (isub (487895591/1250000000) (4223479657/10000000000) (imul_nn (1015752819/2500000000) (4063633109/10000000000) pt106.1 hd14.1 (by norm_num)) (imul_nx (-39961637/2500000000) (39961637/2500000000) pt106.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-566539227/625000000) := sin_encl2 _ (2627/512) (iadd (-9208205863/10000000000) (-566539227/625000000) (imul_py (-1827423169/2000000000) (-182714353/200000000) pt106.2 hd14.1 (by norm_num)) (imul_px (-35545009/5000000000) (35545009/5000000000) pt106.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4223479657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-566539227/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (960585623/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1061070591/10000000000) := imul_nn (960585623/10000000000) (1061070591/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-578347549/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1115421919/5000000000) := imul_px (-578347549/2500000000) (-1115421919/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1345374493/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-217963057/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-689602783/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (256977117/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp162 rp163 h1 h2
  have hx15r : (19191951775204707577/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2401278889259393/64000000000000) := imul_nn (19191951775204707577/512000000000000000) (2401278889259393/64000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6363127/1048576) (6401033/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (18953/1048576) (by norm_num) hx15
  have hc15r : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2460596843/2500000000) := cos_encl2 _ (12465/2048) (isub (9770114897/10000000000) (2460596843/2500000000) (imul_nn (980545013/1000000000) (9807052139/10000000000) pt109.1 hd15.1 (by norm_num)) (imul_nx (-35335233/10000000000) (35335233/10000000000) pt109.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-222167803/1250000000) := sin_encl2 _ (12465/2048) (iadd (-2132186493/10000000000) (-222167803/1250000000) (imul_py (-195492413/1000000000) (-1954604787/10000000000) pt109.2 hd15.1 (by norm_num)) (imul_px (-177262363/10000000000) (177262363/10000000000) pt109.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2460596843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-222167803/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (144870829/625000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1192505713/5000000000) := imul_nn (144870829/625000000) (1192505713/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-129168081/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-42166967/1000000000) := imul_px (-129168081/2500000000) (-42166967/1000000000) hp15 hs15 (by norm_num)
  have hS15 : (972558771/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2167048369/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1206275107/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (23071141/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp164 rp165 h1 h2
  have hx16r : (9824668137253336627/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (157344409987158363/4096000000000000) := imul_nn (9824668137253336627/256000000000000000) (157344409987158363/4096000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (177863/262144) (187449/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1427/2048) (4793/262144) (by norm_num) hx16
  have hc16r : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311459181/400000000) := cos_encl2 _ (1427/2048) (isub (3775262333/5000000000) (311459181/400000000) (imul_nn (1916965287/2500000000) (7669143043/10000000000) pt112.1 hd16.1 (by norm_num)) (imul_px (-58668241/5000000000) (58668241/5000000000) pt112.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6557716643/10000000000) := sin_encl2 _ (1427/2048) (iadd (6276201131/10000000000) (6557716643/10000000000) (imul_nn (3208211273/5000000000) (1604373807/2500000000) pt112.2 hd16.1 (by norm_num)) (imul_px (-28044283/2000000000) (28044283/2000000000) pt112.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (311459181/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6557716643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (216370523/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (364829439/2000000000) := imul_nn (216370523/1250000000) (364829439/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (1438824433/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (48008861/312500000) := imul_nn (1438824433/10000000000) (48008861/312500000) hp16 hs16 (by norm_num)
  have hS16 : (540704591/2000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (997798891/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (116274663/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (407142029/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp166 rp167 h1 h2
  have hx17r : (5019745742329935253/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (643139429100964197/16384000000000000) := imul_nn (5019745742329935253/128000000000000000) (643139429100964197/16384000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (397739/262144) (407637/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1573/1024) (4949/262144) (by norm_num) hx17
  have hc17r : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (53524169/1000000000) := cos_encl2 _ (1573/1024) (isub (15782801/1000000000) (53524169/1000000000) (imul_nn (346503969/10000000000) (346565731/10000000000) pt115.1 hd17.1 (by norm_num)) (imul_px (-188675959/10000000000) (188675959/10000000000) pt115.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000535599/10000000000) := sin_encl2 _ (1573/1024) (iadd (9985669011/10000000000) (10000535599/10000000000) (imul_nn (2498052951/2500000000) (4996996403/5000000000) pt115.2 hd17.1 (by norm_num)) (imul_px (-6542793/10000000000) (6542793/10000000000) pt115.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (53524169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (10000535599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (35035457/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (121475043/10000000000) := imul_nn (35035457/10000000000) (121475043/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (443333831/2000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2269657813/10000000000) := imul_nn (443333831/2000000000) (2269657813/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (684639603/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (4112670607/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2449218481/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3898225929/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp168 rp169 h1 h2
  have hx18r : (2560508081025431561/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (32805719452131631/819200000000000) := imul_nn (2560508081025431561/64000000000000000) (32805719452131631/819200000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (151311/65536) (153841/65536) hx18r (by norm_num)
  have hd18 := dtrig _ (149/64) (1265/65536) (by norm_num) hx18
  have hc18r : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53826257/80000000) := cos_encl2 _ (149/64) (isub (-7010092399/10000000000) (-53826257/80000000) (imul_py (-1373965431/2000000000) (-6868547369/10000000000) pt118.1 hd18.1 (by norm_num)) (imul_px (-35066311/2500000000) (35066311/2500000000) pt118.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (14798683/20000000) := sin_encl2 _ (149/64) (iadd (7132779907/10000000000) (14798683/20000000) (imul_nn (45408649/62500000) (7266737567/10000000000) pt118.2 hd18.1 (by norm_num)) (imul_nx (-132603933/10000000000) (132603933/10000000000) pt118.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-53826257/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (14798683/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-386017779/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-724453247/5000000000) := imul_px (-386017779/2500000000) (-724453247/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (48000417/312500000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1629808687/10000000000) := imul_nn (48000417/312500000) (1629808687/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (2332983/19531250) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2663764113/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (159409273/400000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (691004327/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp170 rp171 h1 h2
  have hx19r : (20867239045345891413/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (83548456033873159/2048000000000000) := imul_nn (20867239045345891413/512000000000000000) (83548456033873159/2048000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3205717/1048576) (3246507/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (6301/2048) (20395/1048576) (by norm_num) hx19
  have hc19r : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2491104519/2500000000) := cos_encl2 _ (6301/2048) (isub (-1951474/1953125) (-2491104519/2500000000) (imul_py (-498946313/500000000) (-1247129837/1250000000) pt121.1 hd19.1 (by norm_num)) (imul_px (-631031/500000000) (631031/500000000) pt121.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (33718431/400000000) := sin_encl2 _ (6301/2048) (iadd (454654059/10000000000) (33718431/400000000) (imul_nn (10136657/156250000) (324434393/5000000000) pt121.2 hd19.1 (by norm_num)) (imul_nx (-194091989/10000000000) (194091989/10000000000) pt121.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2491104519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (33718431/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-534841923/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-32578703/156250000) := imul_px (-534841923/2500000000) (-32578703/156250000) hp19 hc19 (by norm_num)
  have hi19 : (95135563/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (90246439/5000000000) := imul_nn (95135563/10000000000) (90246439/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-236220099/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (578727121/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1020091847/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2854263747/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp172 rp173 h1 h2
  have hx20r : (21230754622670458263/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (680031226096959349/16384000000000000) := imul_nn (21230754622670458263/512000000000000000) (680031226096959349/16384000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (3950197/1048576) (3991947/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (1939/512) (20875/1048576) (by norm_num) hx20
  have hc20r : (-4053829281/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3933269347/5000000000) := cos_encl2 _ (1939/512) (isub (-4053829281/5000000000) (-3933269347/5000000000) (imul_py (-3993945041/5000000000) (-3993153587/5000000000) pt124.1 hd20.1 (by norm_num)) (imul_nx (-748553/62500000) (748553/62500000) pt124.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-617513523/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2927949/5000000) := sin_encl2 _ (1939/512) (iadd (-617513523/1000000000) (-2927949/5000000) (imul_py (-3008056351/5000000000) (-375932533/625000000) pt124.2 hd20.1 (by norm_num)) (imul_nx (-2484727/156250000) (2484727/156250000) pt124.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4053829281/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3933269347/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-617513523/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2927949/5000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-845002187/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1601810527/10000000000) := imul_px (-845002187/5000000000) (-1601810527/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-643589359/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-298099311/2500000000) := imul_px (-643589359/5000000000) (-298099311/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-263488477/1000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-511541703/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (279318867/1000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (18064521/40000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp174 rp175 h1 h2
  have hx21r : (21576530516139222847/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (4319416208521379/102400000000000) := imul_nn (21576530516139222847/512000000000000000) (4319416208521379/102400000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4657889/1048576) (4700447/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9139/2048) (21279/1048576) (by norm_num) hx21
  have hc21r : (-667633617/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2276776361/10000000000) := cos_encl2 _ (9139/2048) (isub (-667633617/2500000000) (-2276776361/10000000000) (imul_py (-1236955057/5000000000) (-494680143/2000000000) pt127.1 hd21.1 (by norm_num)) (imul_nx (-98312177/5000000000) (98312177/5000000000) pt127.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-243484023/250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818479281/5000000000) := sin_encl2 _ (9139/2048) (iadd (-243484023/250000000) (-4818479281/5000000000) (imul_py (-4844578639/5000000000) (-2421790551/2500000000) pt127.2 hd21.1 (by norm_num)) (imul_nx (-25101821/5000000000) (25101821/5000000000) pt127.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-667633617/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2276776361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-243484023/250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4818479281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-4239253/78125000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-451742603/10000000000) := imul_px (-4239253/78125000) (-451742603/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-98946761/500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-382420059/2000000000) := imul_px (-98946761/500000000) (-382420059/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1588754577/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1474826009/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (16285069/200000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (520805991/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (1623781/8388608) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3326947/16777216) := rpow_mid 22 (by norm_num) rp176 rp177 h1 h2
  have hx22r : (21906217866943702451/512000000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (701666636912541351/16384000000000000) := imul_nn (21906217866943702451/512000000000000000) (701666636912541351/16384000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5333545/1048576) (5376471/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (10459/2048) (21463/1048576) (by norm_num) hx22
  have hc22r : (3654111697/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1008209911/2500000000) := cos_encl2 _ (10459/2048) (isub (3654111697/10000000000) (1008209911/2500000000) (imul_nn (1921536527/5000000000) (3843878287/10000000000) pt130.1 hd22.1 (by norm_num)) (imul_nx (-188961357/10000000000) (188961357/10000000000) pt130.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-931039629/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1830220783/2000000000) := sin_encl2 _ (10459/2048) (iadd (-931039629/1000000000) (-1830220783/2000000000) (imul_py (-2307929263/2500000000) (-9229783153/10000000000) pt130.2 hd22.1 (by norm_num)) (imul_px (-39339619/5000000000) (39339619/5000000000) pt130.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (3654111697/10000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (1008209911/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-931039629/1000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-1830220783/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (141465119/2000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (799718127/10000000000) := imul_nn (141465119/2000000000) (799718127/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-230783187/1250000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-885688583/5000000000) := imul_px (-230783187/1250000000) (-885688583/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-2470183559/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-337553941/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-516006023/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (832652789/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (316456819/10000000000) (1177196853/10000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-14298506741/10000000000) (11536388129/10000000000) hT hI22 (by norm_num)
  have e3 := icmul (1556116309/1000000000) (8796899397/5000000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (98694573/625000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (947105743/312500000) := iadd (98694573/625000000) (947105743/312500000) (iadd (-6991024961/5000000000) (6356792491/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-6844868993/2000000000) (-9344706171/10000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (-79362219/2000000000) (491818241/10000000000) hM hI22 (by norm_num)
  have f3 := icmul (-2538615057/625000000) (-9742574413/2500000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (2127067223/5000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (7917486459/2500000000) := isub (2127067223/5000000000) (7917486459/2500000000) (isub (-17358081603/5000000000) (-2236973769/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-38111567/1000000000) (-41444859/1250000000) hM hr22 (by norm_num)
  have u2 := imul_px (-6394993097/2500000000) (-612976073/250000000) hT hi22 (by norm_num)
  have hY := iadd (-12980544029/5000000000) (-388290653/156250000) u1 u2 (by norm_num)
  have v1 := imul_nn (979065721/1000000000) (11080079031/10000000000) hT hr22 (by norm_num)
  have v2 := imul_nx (415166523/5000000000) (879860901/10000000000) hM hi22 (by norm_num)
  have hYI := isub (8910796309/10000000000) (2049949197/2000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1922136576177/10000000000) (-239800877571/1250000000) hm hsq (by norm_num)
  have hwi := imul_nn (1297668457/2000000000) (8659362793/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-76858373127/5000000000) (-135693838727/10000000000) hw hr22 (by norm_num)
  have g2 := imul_px (-63949931/400000000) (-143666267/1250000000) hwi hi22 (by norm_num)
  have hZ := iadd (-155315494529/10000000000) (-136843168863/10000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (14341783/312500000) (34625247/500000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (84955559783/2500000000) (4435968049/125000000) hw hi22 (by norm_num)
  have hZI := isub (-22151156679/625000000) (-21195608387/625000000) g3 g4 (by norm_num)
  have hPR2 : (3354024449/2500000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (42769582469/10000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-553308223/2500000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (6482491339/2500000000) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3354024449/2500000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 22 σ t (67/128) (17/32) (28375/2048) (3326947/16777216) (3354024449/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (56777/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (56777/4096) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp72 rp73 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19677408735351236009/2048000000000000000) := imul_nn (78672204993448089/8192000000000000) (19677408735351236009/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (870411/262144) (871669/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6805/2048) (629/262144) (by norm_num) hx2
  have hc2r : (-2460168609/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9831999867/10000000000) := cos_encl2 _ (6805/2048) (isub (-2460168609/2500000000) (-9831999867/10000000000) (imul_py (-983635131/1000000000) (-9836322993/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2161563/5000000000) (2161563/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7130161/39062500) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-444528117/2500000000) := sin_encl2 _ (6805/2048) (iadd (-7130161/39062500) (-444528117/2500000000) (imul_py (-450429859/2500000000) (-225214281/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-1180089/500000000) (1180089/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2460168609/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9831999867/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7130161/39062500) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-444528117/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6883453467/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1368048117/2000000000) := imul_px (-6883453467/10000000000) (-1368048117/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1276793957/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-618527117/5000000000) := imul_px (-1276793957/10000000000) (-618527117/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3116546533/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (631951883/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1276793957/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-618527117/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp75 rp76 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62375909913759756223/4096000000000000000) := imul_nn (124692494763724703/8192000000000000) (62375909913759756223/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783843/1048576) (2791837/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5445/2048) (3997/1048576) (by norm_num) hx3
  have hc3r : (-8874214847/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-883874993/1000000000) := cos_encl2 _ (5445/2048) (isub (-8874214847/10000000000) (-883874993/1000000000) (imul_py (-8856514561/10000000000) (-1107056277/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8850143/5000000000) (8850143/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4609712881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2338632893/5000000000) := sin_encl2 _ (5445/2048) (iadd (4609712881/10000000000) (2338632893/5000000000) (imul_nn (928694493/2000000000) (2321753101/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-1054987/312500000) (1054987/312500000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8874214847/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-883874993/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4609712881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2338632893/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5036332693/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-6216667/12500000) := imul_px (-5036332693/10000000000) (-6216667/12500000) hp3 hc3 (by norm_num)
  have hi3 : (2593764971/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2654462057/10000000000) := imul_nn (2593764971/10000000000) (2654462057/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-23997327/125000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-362714837/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (658485507/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1417407823/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp78 rp79 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3935481747067726303/204800000000000000) := imul_nn (157344409987001733/8192000000000000) (3935481747067726303/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (192459/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (371/1024) (2507/524288) (by norm_num) hx4
  have hc4r : (145840153/156250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4683886221/5000000000) := cos_encl2 _ (371/1024) (isub (145840153/156250000) (4683886221/5000000000) (imul_nn (1870143533/2000000000) (9350824569/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16947873/10000000000) (16947873/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (43744361/125000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (358901551/1000000000) := sin_encl2 _ (371/1024) (iadd (43744361/125000000) (358901551/1000000000) (imul_nn (1772130967/5000000000) (443037807/1250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-22356527/5000000000) (22356527/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (145840153/156250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4683886221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (43744361/125000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (358901551/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (903537451/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2291760817/5000000000) := imul_nn (903537451/2000000000) (2291760817/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1693835151/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (351211141/2000000000) := imul_nn (1693835151/10000000000) (351211141/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (519580219/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2769947449/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (602161233/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (396682941/1250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp81 rp82 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9137905635432142723/409600000000000000) := imul_nn (365342406122328909/16384000000000000) (9137905635432142723/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3628081/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7075/2048) (5681/1048576) (by norm_num) hx5
  have hc5r : (-9530831859/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1187166001/1250000000) := cos_encl2 _ (7075/2048) (isub (-9530831859/10000000000) (-1187166001/1250000000) (imul_py (-9514149751/10000000000) (-2378502529/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-4170527/2500000000) (4170527/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-626132371/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3027524689/10000000000) := sin_encl2 _ (7075/2048) (iadd (-626132371/2000000000) (-3027524689/10000000000) (imul_py (-769778967/2500000000) (-769767669/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-51545987/10000000000) (51545987/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9530831859/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1187166001/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-626132371/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3027524689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-831293823/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2045051193/5000000000) := imul_px (-831293823/2000000000) (-2045051193/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-682652863/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1303828397/10000000000) := imul_px (-682652863/5000000000) (-1303828397/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-77928401/500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1320154937/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1645500439/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1869635131/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp84 rp85 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20346145476882362053/819200000000000000) := imul_nn (406729399514556467/16384000000000000) (20346145476882362053/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6265097/1048576) (6277879/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12249/2048) (6391/1048576) (by norm_num) hx6
  have hc6r : (9528437391/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9564897633/10000000000) := cos_encl2 _ (12249/2048) (isub (9528437391/10000000000) (9564897633/10000000000) (imul_nn (190931577/200000000) (4773378087/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-18141459/10000000000) (18141459/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1517334541/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2918240123/10000000000) := sin_encl2 _ (12249/2048) (iadd (-1517334541/5000000000) (-2918240123/10000000000) (imul_py (-1488241123/5000000000) (-2976426959/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14546709/2500000000) (14546709/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528437391/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9564897633/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1517334541/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2918240123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (186499623/500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (379704957/1000000000) := imul_nn (186499623/500000000) (379704957/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1204695479/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-45694853/400000000) := imul_px (-1204695479/10000000000) (-45694853/400000000) hp6 hs6 (by norm_num)
  have hS6 : (54285611/250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2476894633/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2755031/62500000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (363631903/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp86 rp87 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27620735133241023627/1024000000000000000) := imul_nn (441721603835344033/16384000000000000) (27620735133241023627/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1916095/1048576) (1930049/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (939/512) (6977/1048576) (by norm_num) hx7
  have hc7r : (-66646201/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-253729713/1000000000) := cos_encl2 _ (939/512) (isub (-66646201/250000000) (-253729713/1000000000) (imul_py (-2601601381/10000000000) (-2601543789/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-64246659/10000000000) (64246659/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (301191581/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9672965333/10000000000) := sin_encl2 _ (939/512) (iadd (301191581/312500000) (9672965333/10000000000) (imul_nn (9655441091/10000000000) (4827827417/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-17310499/10000000000) (17310499/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-66646201/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-253729713/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (301191581/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9672965333/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-488710773/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-916252369/10000000000) := imul_px (-488710773/5000000000) (-916252369/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (217528721/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3546550509/10000000000) := imul_nn (217528721/625000000) (3546550509/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (597001447/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (195080283/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (245079031/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (854762863/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp89 rp90 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118064452412006636879/4096000000000000000) := imul_nn (472033229961110527/16384000000000000) (118064452412006636879/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3856187/1048576) (3870917/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3773/1024) (7365/1048576) (by norm_num) hx8
  have hc8r : (-2149507691/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4262618617/5000000000) := cos_encl2 _ (3773/1024) (isub (-2149507691/2500000000) (-4262618617/5000000000) (imul_py (-2140434899/2500000000) (-4280764201/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-1134099/312500000) (1134099/312500000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5227012769/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1276653307/2500000000) := sin_encl2 _ (3773/1024) (iadd (-5227012769/10000000000) (-1276653307/2500000000) (imul_py (-206675069/400000000) (-645843659/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-15034011/2500000000) (15034011/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2149507691/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4262618617/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5227012769/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1276653307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1471341301/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2870748387/10000000000) := imul_px (-1471341301/5000000000) (-2870748387/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-447237279/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1719576979/10000000000) := imul_px (-447237279/2500000000) (-1719576979/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-437169927/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1310106123/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (106615769/500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (319279667/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp92 rp93 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124751819827469151247/4096000000000000000) := imul_nn (124692494763777367/4096000000000000) (124751819827469151247/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5567453/1048576) (5582883/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10889/2048) (7715/1048576) (by norm_num) hx9
  have hc9r : (5622862297/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (574409029/1000000000) := cos_encl2 _ (10889/2048) (isub (5622862297/10000000000) (574409029/1000000000) (imul_nn (2841699687/5000000000) (5683553213/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-60537077/10000000000) (60537077/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269649507/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-511612013/625000000) := sin_encl2 _ (10889/2048) (iadd (-8269649507/10000000000) (-511612013/625000000) (imul_py (-822783221/1000000000) (-1645521901/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-41817297/10000000000) (41817297/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5622862297/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (574409029/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269649507/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-511612013/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1780208731/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (925039303/5000000000) := imul_nn (1780208731/10000000000) (925039303/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2663520393/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-129581857/500000000) := imul_px (-2663520393/10000000000) (-129581857/500000000) hp9 hs9 (by norm_num)
  have hS9 : (31529023/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (539972483/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-531205013/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-9349951/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65366936912486797413/2048000000000000000) := imul_nn (52268681610943597/1638400000000000) (65366936912486797413/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (254983/524288) (263161/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (253/512) (4089/524288) (by norm_num) hx10
  have hc10r : (4383254483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (69068403/78125000) := cos_encl2 _ (253/512) (isub (4383254483/5000000000) (69068403/78125000) (imul_nn (4401749199/5000000000) (1100470769/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-4623679/1250000000) (4623679/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4673946403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (481141441/1000000000) := sin_encl2 _ (253/512) (iadd (4673946403/10000000000) (481141441/1000000000) (imul_nn (1185652071/2500000000) (4742752529/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-68661881/10000000000) (68661881/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4383254483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (69068403/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4673946403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (481141441/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2626569969/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2696898449/10000000000) := imul_nn (2626569969/10000000000) (2696898449/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1400380391/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1467736093/10000000000) := imul_nn (1400380391/10000000000) (1467736093/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (166131187/625000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (809217733/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (434587689/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1430336289/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp98 rp99 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136145299903723755351/4096000000000000000) := imul_nn (272161113462508759/8192000000000000) (136145299903723755351/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (238947/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3717/2048) (1059/131072) (by norm_num) hx11
  have hc11r : (-2495667711/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338790309/10000000000) := cos_encl2 _ (3717/2048) (isub (-2495667711/10000000000) (-2338790309/10000000000) (imul_py (-120863423/500000000) (-60429739/250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-78399251/10000000000) (78399251/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4841798131/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30384293/31250000) := sin_encl2 _ (3717/2048) (iadd (4841798131/5000000000) (30384293/31250000) (imul_nn (9703126653/10000000000) (9703443369/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19530391/10000000000) (19530391/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2495667711/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338790309/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4841798131/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (30384293/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-362400589/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-166658341/2500000000) := imul_px (-362400589/5000000000) (-166658341/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2760148413/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (282378251/1000000000) := imul_nn (2760148413/10000000000) (282378251/1000000000) hp11 hs11 (by norm_num)
  have hS11 : (966648907/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (20079981/78125000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3629323791/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4254118799/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp101 rp102 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141085544855063977861/4096000000000000000) := imul_nn (564073809501663301/16384000000000000) (141085544855063977861/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (197409/65536) (198495/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (3093/1024) (543/65536) (by norm_num) hx12
  have hc12r : (-1987357969/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9916433077/10000000000) := cos_encl2 _ (3093/1024) (isub (-1987357969/2000000000) (-9916433077/10000000000) (imul_py (-992678183/1000000000) (-2481610273/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-2001603/2000000000) (2001603/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1125601727/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1290140337/10000000000) := sin_encl2 _ (3093/1024) (iadd (1125601727/10000000000) (1290140337/10000000000) (imul_nn (1207850301/10000000000) (1207891763/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-41124287/5000000000) (41124287/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1987357969/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9916433077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1125601727/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1290140337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-689816343/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2700668569/10000000000) := imul_px (-689816343/2500000000) (-2700668569/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (15327473/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (7164969/200000000) := imul_nn (15327473/500000000) (7164969/200000000) hp12 hs12 (by norm_num)
  have hS12 : (-412983779/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-130431001/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3935873251/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4612367249/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp104 rp105 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14563012966864438811/409600000000000000) := imul_nn (582243504143555973/16384000000000000) (14563012966864438811/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2160797/524288) (2169699/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4229/1024) (4451/524288) (by norm_num) hx13
  have hc13r : (-2786040439/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-678761433/1250000000) := cos_encl2 _ (4229/1024) (isub (-2786040439/5000000000) (-678761433/1250000000) (imul_py (-2750592647/5000000000) (-687623381/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-2215487/312500000) (2215487/312500000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8397568757/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2075965499/2500000000) := sin_encl2 _ (4229/1024) (iadd (-8397568757/10000000000) (-2075965499/2500000000) (imul_py (-4175432923/5000000000) (-8350564907/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-46702911/10000000000) (46702911/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2786040439/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-678761433/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8397568757/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2075965499/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-185588307/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1418166467/10000000000) := imul_px (-185588307/1250000000) (-1418166467/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-447514127/2000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-43374071/200000000) := imul_px (-447514127/2000000000) (-43374071/200000000) hp13 hs13 (by norm_num)
  have hS13 : (-1155337007/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-387149367/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (212287827/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2443663699/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp107 rp108 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18729719750452032763/512000000000000000) := imul_nn (7488325172780633/204800000000000) (18729719750452032763/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5397977/1048576) (5416487/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10561/2048) (9255/1048576) (by norm_num) hx14
  have hc14r : (4218845739/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (875679209/2000000000) := cos_encl2 _ (10561/2048) (isub (4218845739/10000000000) (875679209/2000000000) (imul_nn (4298537171/10000000000) (4298704613/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-9961429/1250000000) (9961429/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2266711799/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2247653143/2500000000) := sin_encl2 _ (10561/2048) (iadd (-2266711799/2500000000) (-2247653143/2500000000) (imul_py (-9028905729/10000000000) (-9028554039/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-37941467/10000000000) (37941467/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4218845739/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (875679209/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2266711799/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2247653143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1059905147/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1122905159/10000000000) := imul_nn (1059905147/10000000000) (1122905159/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-581332147/2500000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-451744251/2000000000) := imul_px (-581332147/2500000000) (-451744251/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1250768867/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-425692309/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-156756493/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (46235611/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp110 rp111 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600605336984495843/16000000000000000) := imul_nn (614727395649988517/16384000000000000) (600605336984495843/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (1600041/262144) (1604823/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (12519/2048) (2391/262144) (by norm_num) hx15
  have hc15r : (9839306917/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1974129887/2000000000) := cos_encl2 _ (12519/2048) (isub (9839306917/10000000000) (1974129887/2000000000) (imul_nn (1231846651/1250000000) (1231897893/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-15466291/10000000000) (15466291/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-357115747/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-401432777/2500000000) := sin_encl2 _ (12519/2048) (iadd (-357115747/2000000000) (-401432777/2500000000) (imul_py (-1695690189/10000000000) (-847809827/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44944273/5000000000) (44944273/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839306917/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1974129887/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-357115747/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-401432777/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (596065509/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2443002821/10000000000) := imul_nn (596065509/2500000000) (2443002821/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-110483457/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-77820191/2000000000) := imul_px (-110483457/2500000000) (-77820191/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (1133493169/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (126081907/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-5344799/50000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-204158511/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp113 rp114 h1 h2
  have hx16r : (314688819974108567/8192000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39354817470664715313/1024000000000000000) := imul_nn (314688819974108567/8192000000000000) (39354817470664715313/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (374817/524288) (384479/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1483/2048) (4831/524288) (by norm_num) hx16
  have hc16r : (3714729171/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3775931493/5000000000) := cos_encl2 _ (1483/2048) (isub (3714729171/5000000000) (3775931493/5000000000) (imul_nn (7490501661/10000000000) (7490819667/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-61043319/10000000000) (61043319/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6555468599/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6693796677/10000000000) := sin_encl2 _ (1483/2048) (iadd (6555468599/10000000000) (6693796677/10000000000) (imul_nn (3312246009/5000000000) (3312386629/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-69023419/10000000000) (69023419/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3714729171/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3775931493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6555468599/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6693796677/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1740505231/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (903961711/5000000000) := imul_nn (1740505231/10000000000) (903961711/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (307150989/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (12519543/78125000) := imul_nn (307150989/2000000000) (12519543/78125000) hp16 hs16 (by norm_num)
  have hS16 : (1796249/6250000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1912616967/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (93359029/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1398342993/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp116 rp117 h1 h2
  have hx17r : (160784857275136913/4096000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (160861354035530591247/4096000000000000000) := imul_nn (160784857275136913/4096000000000000) (160861354035530591247/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1630535/1048576) (1650361/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (801/512) (9913/1048576) (by norm_num) hx17
  have hc17r : (-31107077/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (157967427/10000000000) := cos_encl2 _ (801/512) (isub (-31107077/10000000000) (157967427/10000000000) (imul_nn (63428757/10000000000) (63431593/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-47267917/5000000000) (47267917/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (999875229/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1250049811/1250000000) := sin_encl2 _ (801/512) (iadd (999875229/1000000000) (1250049811/1250000000) (imul_nn (4999675979/5000000000) (499989941/500000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-149917/2500000000) (149917/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-31107077/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (157967427/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (999875229/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1250049811/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-7217873/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (18326839/5000000000) := imul_px (-7217873/10000000000) (18326839/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (283656263/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1160211899/5000000000) := imul_nn (283656263/1250000000) (1160211899/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2866780527/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (965471903/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2736045249/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3718766791/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp119 rp120 h1 h2
  have hx18r : (82014298630276981/2048000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8205331864906068781/204800000000000000) := imul_nn (82014298630276981/2048000000000000) (8205331864906068781/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (615225/262144) (620231/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2413/1024) (2503/262144) (by norm_num) hx18
  have hc18r : (-3570170057/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7005019819/10000000000) := cos_encl2 _ (2413/1024) (isub (-3570170057/5000000000) (-7005019819/10000000000) (imul_py (-7072841171/10000000000) (-3536259381/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-67498943/10000000000) (67498943/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1750359737/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (356841341/500000000) := sin_encl2 _ (2413/1024) (iadd (1750359737/2500000000) (356841341/500000000) (imul_nn (88362147/125000000) (883661751/1250000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-16883203/2500000000) (16883203/2500000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-3570170057/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7005019819/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1750359737/2500000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (356841341/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-804339361/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-38573793/250000000) := imul_px (-804339361/5000000000) (-38573793/250000000) hp18 hc18 (by norm_num)
  have hi18 : (192770373/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1607887197/10000000000) := imul_nn (192770373/1250000000) (1607887197/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (251620361/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (579733973/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4278208233/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1331663497/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-1123234573/10000000000) (-599564141/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (59274491509/10000000000) (73835799189/10000000000) hT hI18 (by norm_num)
  have e3 := icmul (-7239054249/2500000000) (-347164137/125000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (1459751997/500000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (5682888011/1250000000) := iadd (1459751997/500000000) (5682888011/1250000000) (iadd (7268907117/1250000000) (9154529381/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (3486195187/2000000000) (32144097447/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-1290049013/5000000000) (-2038833611/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (1734933357/625000000) (14470984773/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-59201/62500) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (6965261761/10000000000) := isub (-59201/62500) (6965261761/10000000000) (isub (9734904773/5000000000) (34724195473/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (735312929/10000000000) (194800939/2500000000) hM hr18 (by norm_num)
  have u2 := imul_nn (10683319011/5000000000) (22287844577/10000000000) hT hi18 (by norm_num)
  have hY := iadd (22101950951/10000000000) (23067048333/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11149408179/5000000000) (-2672195743/1250000000) hT hr18 (by norm_num)
  have v2 := imul_py (-389410181/5000000000) (-734937047/10000000000) hM hi18 (by norm_num)
  have hYI := isub (-21563879311/10000000000) (-10299372791/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1923967257143/10000000000) (-480515528321/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (1082420349/2500000000) (1624403/2500000) hT h2s (by norm_num)
  have g1 := imul_nx (296564904363/10000000000) (7737612971/250000000) hw hr18 (by norm_num)
  have g2 := imul_nn (333853719/5000000000) (208948543/2000000000) hwi hi18 (by norm_num)
  have hZ := iadd (297232611801/10000000000) (62109852311/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1045257017/10000000000) (-133609787/2000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-309352232021/10000000000) (-59282660881/2000000000) hw hi18 (by norm_num)
  have hZI := isub (73842011847/2500000000) (154342091543/5000000000) g3 g4 (by norm_num)
  have hPR2 : (19037592679/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (8962464169/2500000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (1097328727/5000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (9588147429/5000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19037592679/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (1097328727/5000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (33/64) (67/128) (56777/4096) (3779813/16777216) (19037592679/10000000000) (1097328727/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (56777/4096) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56777/4096) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp72 rp73 h1 h2
  have hx2r : (19677408735299568939/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (19677408735299568939/2048000000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3486307/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3407/1024) (2461/1048576) (by norm_num) hx2
  have hc2r : (-2458167169/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9823981539/10000000000) := cos_encl2 _ (3407/1024) (isub (-2458167169/2500000000) (-9823981539/10000000000) (imul_py (-9828338643/10000000000) (-2457077893/2500000000) pt51.1 hd2.1 (by norm_num)) (imul_nx (-4330033/10000000000) (4330033/10000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1867995091/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-455463983/2500000000) := sin_encl2 _ (3407/1024) (iadd (-1867995091/10000000000) (-455463983/2500000000) (imul_py (-1844928053/10000000000) (-184492297/1000000000) pt51.2 hd2.1 (by norm_num)) (imul_nx (-11533519/5000000000) (11533519/5000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2458167169/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9823981539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1867995091/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-455463983/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3438926759/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3417331069/5000000000) := imul_px (-3438926759/5000000000) (-3417331069/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1306643907/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-79217943/625000000) := imul_px (-1306643907/10000000000) (-79217943/625000000) hp2 hs2 (by norm_num)
  have hS2 : (1561073241/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1582668931/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1306643907/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-79217943/625000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp75 rp76 h1 h2
  have hx3r : (31187954956828182653/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (31187954956828182653/2048000000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2790981/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5459/2048) (4027/1048576) (by norm_num) hx3
  have hc3r : (-1113206289/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8870384341/10000000000) := cos_encl2 _ (5459/2048) (isub (-1113206289/1250000000) (-8870384341/10000000000) (imul_py (-88880501/100000000) (-8887984553/10000000000) pt52.1 hd3.1 (by norm_num)) (imul_px (-4400053/2500000000) (4400053/2500000000) pt52.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687719/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4616989679/10000000000) := sin_encl2 _ (5459/2048) (iadd (4548687719/10000000000) (4616989679/10000000000) (imul_nn (22914109/50000000) (2291427799/5000000000) pt52.2 hd3.1 (by norm_num)) (imul_nx (-34134081/10000000000) (34134081/10000000000) pt52.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1113206289/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8870384341/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687719/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4616989679/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1263543271/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-311945841/625000000) := imul_px (-1263543271/2500000000) (-311945841/625000000) hp3 hc3 (by norm_num)
  have hi3 : (2559427707/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (26202539/100000000) := imul_nn (2559427707/10000000000) (26202539/100000000) hp3 hs3 (by norm_num)
  have hS3 : (-966013301/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-912897797/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (6263919/50000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (338191703/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp78 rp79 h1 h2
  have hx4r : (39354817470625539183/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (39354817470625539183/2048000000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (384179/1048576) (394061/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (95/256) (4941/1048576) (by norm_num) hx4
  have hc4r : (9302121509/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9336400451/10000000000) := cos_encl2 _ (95/256) (isub (9302121509/10000000000) (9336400451/10000000000) (imul_nn (291225289/312500000) (1164914089/1250000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-17087739/10000000000) (17087739/10000000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (716479129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (458782883/1250000000) := sin_encl2 _ (95/256) (iadd (716479129/2000000000) (458782883/1250000000) (imul_nn (453288653/1250000000) (725269897/2000000000) pt53.2 hd4.1 (by norm_num)) (imul_px (-43913579/10000000000) (43913579/10000000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9302121509/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9336400451/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (716479129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (458782883/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2251184501/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (571021469/1250000000) := imul_nn (2251184501/5000000000) (571021469/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (433483563/2500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1795809011/10000000000) := imul_nn (433483563/2500000000) (1795809011/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (100404/390625) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1371188079/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (746679513/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3148575823/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp81 rp82 h1 h2
  have hx5r : (91379056354217922759/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (91379056354217922759/4096000000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (906961/262144) (909871/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7097/2048) (1455/262144) (by norm_num) hx5
  have hc5r : (-9498181557/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9462722433/10000000000) := cos_encl2 _ (7097/2048) (isub (-9498181557/10000000000) (-9462722433/10000000000) (imul_py (-2370131253/2500000000) (-4740189489/5000000000) pt54.1 hd5.1 (by norm_num)) (imul_nx (-3531309/2000000000) (3531309/2000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-808439897/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1564234733/5000000000) := sin_encl2 _ (7097/2048) (iadd (-808439897/2500000000) (-1564234733/5000000000) (imul_py (-795284757/2500000000) (-1590545013/5000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-657757/125000000) (657757/125000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9498181557/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9462722433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-808439897/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1564234733/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4142230067/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4075199211/10000000000) := imul_px (-4142230067/10000000000) (-4075199211/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1410267441/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-269460219/2000000000) := imul_px (-1410267441/10000000000) (-269460219/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1571887667/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1332823053/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1576450611/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (225159341/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp84 rp85 h1 h2
  have hx6r : (101730727384308249017/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (101730727384308249017/4096000000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (392367/65536) (393169/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6137/1024) (401/65536) (by norm_num) hx6
  have hc6r : (1912940121/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799938011/5000000000) := cos_encl2 _ (6137/1024) (isub (1912940121/2000000000) (4799938011/5000000000) (imul_nn (9582198623/10000000000) (2395594501/2500000000) pt55.1 hd6.1 (by norm_num)) (imul_nx (-8749009/5000000000) (8749009/5000000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2918358237/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1400519941/5000000000) := sin_encl2 _ (6137/1024) (iadd (-2918358237/10000000000) (-1400519941/5000000000) (imul_py (-2859725827/10000000000) (-714918073/2500000000) pt55.2 hd6.1 (by norm_num)) (imul_px (-5863241/1000000000) (5863241/1000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1912940121/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799938011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2918358237/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1400519941/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3744188021/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (762187041/2000000000) := imul_nn (3744188021/10000000000) (762187041/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-231704537/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-548246119/5000000000) := imul_px (-231704537/2000000000) (-548246119/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1086150177/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (309764019/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (208963963/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (70478249/1000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp86 rp87 h1 h2
  have hx7r : (110482940532860476483/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (110482940532860476483/4096000000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (241255/131072) (242969/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3783/2048) (857/131072) (by norm_num) hx7
  have hc7r : (-2791570551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2665706799/10000000000) := cos_encl2 _ (3783/2048) (isub (-2791570551/10000000000) (-2665706799/10000000000) (imul_py (-2728667839/10000000000) (-2728609511/10000000000) pt56.1 hd7.1 (by norm_num)) (imul_px (-7862839/1250000000) (7862839/1250000000) pt56.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2400617883/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9638359371/10000000000) := sin_encl2 _ (3783/2048) (iadd (2400617883/2500000000) (9638359371/10000000000) (imul_nn (962031263/1000000000) (9620518273/10000000000) pt56.2 hd7.1 (by norm_num)) (imul_nx (-8920549/5000000000) (8920549/5000000000) pt56.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2791570551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2665706799/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2400617883/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9638359371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-255879289/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-24065571/250000000) := imul_px (-255879289/2500000000) (-24065571/250000000) hp7 hc7 (by norm_num)
  have hi7 : (3467582567/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (220866399/625000000) := imul_nn (3467582567/10000000000) (220866399/625000000) hp7 hs7 (by norm_num)
  have hS7 : (574391599/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (47359041/312500000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3885510493/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2119322437/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp89 rp90 h1 h2
  have hx8r : (118064452411902962077/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (118064452411902962077/4096000000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1935243/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3787/1024) (3701/524288) (by norm_num) hx8
  have hc8r : (-852759709/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8452792841/10000000000) := cos_encl2 _ (3787/1024) (isub (-852759709/1000000000) (-8452792841/10000000000) (imul_py (-132660949/156250000) (-1698017839/2000000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-18648177/5000000000) (18648177/5000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671689541/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5223379723/10000000000) := sin_encl2 _ (3787/1024) (iadd (-2671689541/5000000000) (-5223379723/10000000000) (imul_py (-5283445223/10000000000) (-2641656791/5000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-59933859/10000000000) (59933859/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-852759709/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8452792841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671689541/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5223379723/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2918576623/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1423176901/5000000000) := imul_px (-2918576623/10000000000) (-1423176901/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-228596947/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-87944819/500000000) := imul_px (-228596947/1250000000) (-87944819/500000000) hp8 hs8 (by norm_num)
  have hS8 : (-70791737/400000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-133086449/1000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2056734917/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1239874247/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp92 rp93 h1 h2
  have hx9r : (31187954956841354917/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (31187954956841354917/1024000000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5582873/1048576) (5598183/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10919/2048) (7655/1048576) (by norm_num) hx9
  have hc9r : (574385731/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862916081/10000000000) := cos_encl2 _ (10919/2048) (isub (574385731/1000000000) (5862916081/10000000000) (imul_nn (580330937/1000000000) (5803464021/10000000000) pt58.1 hd9.1 (by norm_num)) (imul_nx (-2972603/500000000) (2972603/500000000) pt58.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4093032377/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101112791/10000000000) := sin_encl2 _ (10919/2048) (iadd (-4093032377/5000000000) (-8101112791/10000000000) (imul_py (-8143697279/10000000000) (-4071740133/5000000000) pt58.2 hd9.1 (by norm_num)) (imul_px (-1694699/400000000) (1694699/400000000) pt58.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (574385731/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862916081/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4093032377/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101112791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1818515979/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (236043809/1250000000) := imul_nn (1818515979/10000000000) (236043809/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-329574887/1250000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1282413739/5000000000) := imul_px (-329574887/1250000000) (-1282413739/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (24361277/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (278742991/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-579864179/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-10634873/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp95 rp96 h1 h2
  have hx10r : (13073387382486980647/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (13073387382486980647/409600000000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (525881/1048576) (542151/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1043/2048) (8135/1048576) (by norm_num) hx10
  have hc10r : (8692883349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4384397589/5000000000) := cos_encl2 _ (1043/2048) (isub (8692883349/10000000000) (4384397589/5000000000) (imul_nn (4365353943/5000000000) (8730970641/10000000000) pt59.1 hd10.1 (by norm_num)) (imul_px (-37824537/10000000000) (37824537/10000000000) pt59.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1201895357/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (98864007/200000000) := sin_encl2 _ (1043/2048) (iadd (1201895357/2500000000) (98864007/200000000) (imul_nn (2437658763/5000000000) (1218866063/2500000000) pt59.2 hd10.1 (by norm_num)) (imul_px (-33868049/5000000000) (33868049/5000000000) pt59.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8692883349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4384397589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1201895357/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (98864007/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1302255347/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (534989343/2000000000) := imul_nn (1302255347/5000000000) (534989343/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1440419333/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1507937781/10000000000) := imul_nn (1440419333/10000000000) (1507937781/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (82913539/312500000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3232432697/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (430277577/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1422858797/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp98 rp99 h1 h2
  have hx11r : (68072649951809955109/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (68072649951809955109/2048000000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (119449/65536) (120487/65536) hx11r (by norm_num)
  have hd11 := dtrig _ (3749/2048) (519/65536) (by norm_num) hx11
  have hc11r : (-1322559817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-155747929/625000000) := cos_encl2 _ (3749/2048) (isub (-1322559817/5000000000) (-155747929/625000000) (imul_py (-1284291761/5000000000) (-40132859/156250000) pt60.1 hd11.1 (by norm_num)) (imul_px (-4783507/625000000) (4783507/625000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1928769227/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9684832021/10000000000) := sin_encl2 _ (3749/2048) (iadd (1928769227/2000000000) (9684832021/10000000000) (imul_nn (9664187549/10000000000) (9664490607/10000000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-10170707/5000000000) (10170707/5000000000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1322559817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-155747929/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1928769227/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9684832021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-384102783/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-710293799/10000000000) := imul_px (-384102783/5000000000) (-710293799/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2748818299/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2812705243/10000000000) := imul_nn (2748818299/10000000000) (2812705243/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (942513841/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1261069449/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3609373453/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (105889101/250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp101 rp102 h1 h2
  have hx12r : (141085544854960075951/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (141085544854960075951/4096000000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3175909/1048576) (3193371/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1555/512) (8731/1048576) (by norm_num) hx12
  have hc12r : (-9954149873/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968218541/5000000000) := cos_encl2 _ (1555/512) (isub (-9954149873/10000000000) (-4968218541/5000000000) (imul_py (-9945465861/10000000000) (-4972560547/5000000000) pt61.1 hd12.1 (by norm_num)) (imul_px (-2171003/2500000000) (2171003/2500000000) pt61.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (960085413/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (562872009/5000000000) := sin_encl2 _ (1555/512) (iadd (960085413/10000000000) (562872009/5000000000) (imul_nn (521448319/5000000000) (1042932793/10000000000) pt61.2 hd12.1 (by norm_num)) (imul_nx (-3312449/400000000) (3312449/400000000) pt61.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954149873/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4968218541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (960085413/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (562872009/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-172755371/625000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-541223303/2000000000) := imul_px (-172755371/625000000) (-541223303/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (261472293/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (31259859/1000000000) := imul_nn (261472293/10000000000) (31259859/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-439529127/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-183977617/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1935422873/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (454816263/1000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp104 rp105 h1 h2
  have hx13r : (145630129668540429423/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (145630129668540429423/4096000000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2169661/524288) (2178755/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8493/2048) (4547/524288) (by norm_num) hx13
  have hc13r : (-5430903341/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1321060753/2500000000) := cos_encl2 _ (8493/2048) (isub (-5430903341/10000000000) (-1321060753/2500000000) (imul_py (-5357673923/10000000000) (-535747243/1000000000) pt62.1 hd13.1 (by norm_num)) (imul_nx (-36614709/5000000000) (36614709/5000000000) pt62.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8490121783/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8396873083/10000000000) := sin_encl2 _ (8493/2048) (iadd (-8490121783/10000000000) (-8396873083/10000000000) (imul_py (-527728513/625000000) (-4221669329/5000000000) pt62.2 hd13.1 (by norm_num)) (imul_nx (-1858623/400000000) (1858623/400000000) pt62.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5430903341/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1321060753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8490121783/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8396873083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-289417811/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-138007551/1000000000) := imul_px (-289417811/2000000000) (-138007551/1000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2262231813/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-87719803/400000000) := imul_px (-2262231813/10000000000) (-87719803/400000000) hp13 hs13 (by norm_num)
  have hS13 : (-2326147309/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1564053127/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1608613933/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (471033511/2000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp107 rp108 h1 h2
  have hx14r : (1872971975043903083/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (1872971975043903083/51200000000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5416475/1048576) (5434853/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10597/2048) (9189/1048576) (by norm_num) hx14
  have hc14r : (4378123673/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2267596159/5000000000) := cos_encl2 _ (10597/2048) (isub (4378123673/10000000000) (2267596159/5000000000) (imul_nn (445657243/1000000000) (4456743561/10000000000) pt63.1 hd14.1 (by norm_num)) (imul_nx (-78448757/10000000000) (78448757/10000000000) pt63.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8991007407/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2228137997/2500000000) := sin_encl2 _ (10597/2048) (iadd (-8991007407/10000000000) (-2228137997/2500000000) (imul_py (-4475975783/5000000000) (-8951607829/10000000000) pt63.2 hd14.1 (by norm_num)) (imul_px (-39055841/10000000000) (39055841/10000000000) pt63.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4378123673/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2267596159/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8991007407/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2228137997/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1099920713/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1163117909/10000000000) := imul_nn (1099920713/10000000000) (1163117909/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2305878339/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-223911001/1000000000) := imul_px (-2305878339/10000000000) (-223911001/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-306556649/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-200467609/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-348632203/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (23211509/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp110 rp111 h1 h2
  have hx15r : (153754966267926863567/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (153754966267926863567/4096000000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6419281/1048576) (6438063/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3139/512) (9391/1048576) (by norm_num) hx15
  have hc15r : (9870222257/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4948898877/5000000000) := cos_encl2 _ (3139/512) (isub (9870222257/10000000000) (4948898877/5000000000) (imul_nn (2470952951/2500000000) (9884208207/10000000000) pt64.1 hd15.1 (by norm_num)) (imul_nx (-13589547/10000000000) (13589547/10000000000) pt64.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-100368621/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1428792023/10000000000) := sin_encl2 _ (3139/512) (iadd (-100368621/625000000) (-1428792023/10000000000) (imul_py (-1517375407/10000000000) (-189664319/1250000000) pt64.2 hd15.1 (by norm_num)) (imul_px (-88522529/10000000000) (88522529/10000000000) pt64.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9870222257/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4948898877/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-100368621/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1428792023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (478350689/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2449722077/10000000000) := imul_nn (478350689/2000000000) (2449722077/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-397462519/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-173112527/5000000000) := imul_px (-397462519/10000000000) (-173112527/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1165526849/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2048786859/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-43789077/400000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-230167509/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp113 rp114 h1 h2
  have hx16r : (78709634941277366117/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9843383111134959969/256000000000000000) := imul_nn (78709634941277366117/2048000000000000000) (9843383111134959969/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (48059/65536) (49285/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (1521/2048) (613/65536) (by norm_num) hx16
  have hc16r : (3651519699/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (928733969/1250000000) := cos_encl2 _ (1521/2048) (isub (3651519699/5000000000) (928733969/1250000000) (imul_nn (7366294447/10000000000) (7366616703/10000000000) pt65.1 hd16.1 (by norm_num)) (imul_px (-63255049/10000000000) (63255049/10000000000) pt65.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (334670713/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3415759711/5000000000) := sin_encl2 _ (1521/2048) (iadd (334670713/500000000) (3415759711/5000000000) (imul_nn (1690579731/2500000000) (3381307379/5000000000) pt65.2 hd16.1 (by norm_num)) (imul_px (-8613083/1250000000) (8613083/1250000000) pt65.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3651519699/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (928733969/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (334670713/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3415759711/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1710888963/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (8893593/50000000) := imul_nn (1710888963/10000000000) (8893593/50000000) hp16 hc16 (by norm_num)
  have hi16 : (1568071587/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (327094493/2000000000) := imul_nn (1568071587/10000000000) (327094493/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (719103953/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3827505459/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (236672331/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (351326239/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp116 rp117 h1 h2
  have hx17r : (40215338508856601363/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40234462698955033311/1024000000000000000) := imul_nn (40215338508856601363/1024000000000000000) (40234462698955033311/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1650093/1048576) (1669715/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1621/1024) (9811/1048576) (by norm_num) hx17
  have hc17r : (-43133967/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1784279/625000000) := cos_encl2 _ (1621/1024) (isub (-43133967/2000000000) (-1784279/625000000) (imul_py (-122111823/10000000000) (-30526619/2500000000) pt66.1 hd17.1 (by norm_num)) (imul_px (-23389503/2500000000) (23389503/2500000000) pt66.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9997674179/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500099237/2500000000) := sin_encl2 _ (1621/1024) (iadd (9997674179/10000000000) (2500099237/2500000000) (imul_nn (9998816719/10000000000) (1249906801/1250000000) pt66.2 hd17.1 (by norm_num)) (imul_nx (-57127/500000000) (57127/500000000) pt66.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-43133967/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1784279/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9997674179/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2500099237/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-12510637/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-101237/156250000) := imul_px (-12510637/2500000000) (-101237/156250000) hp17 hc17 (by norm_num)
  have hi17 : (2269005423/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2320423441/10000000000) := imul_nn (2269005423/10000000000) (2320423441/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (176648329/625000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3821026291/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (548470017/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3725728397/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp119 rp120 h1 h2
  have hx18r : (20513329662252141631/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2052308466694807453/51200000000000000) := imul_nn (20513329662252141631/512000000000000000) (2052308466694807453/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1240429/524288) (1250451/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (4865/2048) (5011/524288) (by norm_num) hx18
  have hc18r : (-7272437869/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7139574967/10000000000) := cos_encl2 _ (4865/2048) (isub (-7272437869/10000000000) (-7139574967/10000000000) (imul_py (-720617099/1000000000) (-3602920923/5000000000) pt67.1 hd18.1 (by norm_num)) (imul_px (-66266879/10000000000) (66266879/10000000000) pt67.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6864141233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7002207103/10000000000) := sin_encl2 _ (4865/2048) (iadd (6864141233/10000000000) (7002207103/10000000000) (imul_nn (6933015827/10000000000) (6933332509/10000000000) pt67.2 hd18.1 (by norm_num)) (imul_nx (-34437297/5000000000) (34437297/5000000000) pt67.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7272437869/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7139574967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6864141233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7002207103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-204804951/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-786294669/5000000000) := imul_px (-204804951/1250000000) (-786294669/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1511921279/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1577558127/10000000000) := imul_nn (1511921279/10000000000) (1577558127/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (148491707/1250000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2248436953/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (1063567841/2500000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1325821631/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-21781733/200000000) (-70765579/1250000000) hM hS18 (by norm_num)
  have e2 := imul_nn (58970889949/10000000000) (36773423793/5000000000) hT hI18 (by norm_num)
  have e3 := icmul (-1843244559/625000000) (-7076652021/2500000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (5677978071/2000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (4467411487/1000000000) := iadd (5677978071/2000000000) (4467411487/1000000000) (iadd (57881803299/10000000000) (36490361477/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (16466628219/10000000000) (31181692549/10000000000) hT hS18 (by norm_num)
  have f2 := imul_py (-2568779411/10000000000) (-506856549/2500000000) hM hI18 (by norm_num)
  have f3 := icmul (13607291511/5000000000) (14198023143/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-9901991871/10000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (3267944469/5000000000) := isub (-9901991871/10000000000) (3267944469/5000000000) (isub (3698810883/2000000000) (843761799/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (374718553/5000000000) (396809593/5000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (5239401517/2500000000) (5469458731/2500000000) hT hi18 (by norm_num)
  have hY := iadd (10853521587/5000000000) (2267145411/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-22722149291/10000000000) (-1362410047/625000000) hT hr18 (by norm_num)
  have v2 := imul_py (-382064859/5000000000) (-90065623/1250000000) hM hi18 (by norm_num)
  have hYI := isub (-22001624307/10000000000) (-10517215517/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-481448786259/2500000000) (-1923889132141/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4331741333/10000000000) (1300140381/2000000000) hT h2s (by norm_num)
  have g1 := imul_nx (302548753669/10000000000) (315529904253/10000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (654925189/10000000000) (1025523513/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (151601839429/5000000000) (158277713883/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1065100749/10000000000) (-681205023/10000000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-303805378199/10000000000) (-72719222933/2500000000) hw hi18 (by norm_num)
  have hZI := isub (289811790983/10000000000) (37890521647/1250000000) g3 g4 (by norm_num)
  have hPR2 : (3691576807/2000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (35286127671/10000000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (19569449/100000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (9470026873/5000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3691576807/2000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (19569449/100000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (33/64) (67/128) (14201/1024) (3779813/16777216) (3691576807/2000000000) (19569449/100000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (56777/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (56777/4096) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp136 rp137 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19677408735351236009/2048000000000000000) := imul_nn (78672204993448089/8192000000000000) (19677408735351236009/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (870411/262144) (871669/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6805/2048) (629/262144) (by norm_num) hx2
  have hc2r : (-2460168609/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9831999867/10000000000) := cos_encl2 _ (6805/2048) (isub (-2460168609/2500000000) (-9831999867/10000000000) (imul_py (-983635131/1000000000) (-9836322993/10000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-2161563/5000000000) (2161563/5000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-7130161/39062500) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-444528117/2500000000) := sin_encl2 _ (6805/2048) (iadd (-7130161/39062500) (-444528117/2500000000) (imul_py (-450429859/2500000000) (-225214281/1250000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-1180089/500000000) (1180089/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2460168609/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9831999867/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-7130161/39062500) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-444528117/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6846278521/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3401649709/5000000000) := imul_px (-6846278521/10000000000) (-3401649709/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1269898473/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-615186721/5000000000) := imul_px (-1269898473/10000000000) (-615186721/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3153721479/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1598350291/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1269898473/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-615186721/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp138 rp139 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62375909913759756223/4096000000000000000) := imul_nn (124692494763724703/8192000000000000) (62375909913759756223/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783843/1048576) (2791837/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5445/2048) (3997/1048576) (by norm_num) hx3
  have hc3r : (-8874214847/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-883874993/1000000000) := cos_encl2 _ (5445/2048) (isub (-8874214847/10000000000) (-883874993/1000000000) (imul_py (-8856514561/10000000000) (-1107056277/1250000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8850143/5000000000) (8850143/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4609712881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (2338632893/5000000000) := sin_encl2 _ (5445/2048) (iadd (4609712881/10000000000) (2338632893/5000000000) (imul_nn (928694493/2000000000) (2321753101/5000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-1054987/312500000) (1054987/312500000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8874214847/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-883874993/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4609712881/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (2338632893/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1248322857/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1232707623/2500000000) := imul_px (-1248322857/2500000000) (-1232707623/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (1285799067/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (131588831/500000000) := imul_nn (1285799067/5000000000) (131588831/500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1839569949/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-173412991/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1301699661/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (700701589/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp140 rp141 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3935481747067726303/204800000000000000) := imul_nn (157344409987001733/8192000000000000) (3935481747067726303/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (192459/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (371/1024) (2507/524288) (by norm_num) hx4
  have hc4r : (145840153/156250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4683886221/5000000000) := cos_encl2 _ (371/1024) (isub (145840153/156250000) (4683886221/5000000000) (imul_nn (1870143533/2000000000) (9350824569/10000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16947873/10000000000) (16947873/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (43744361/125000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (358901551/1000000000) := sin_encl2 _ (371/1024) (iadd (43744361/125000000) (358901551/1000000000) (imul_nn (1772130967/5000000000) (443037807/1250000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-22356527/5000000000) (22356527/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (145840153/156250000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4683886221/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (43744361/125000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (358901551/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4469022873/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (90682957/200000000) := imul_nn (4469022873/10000000000) (90682957/200000000) hp4 hc4 (by norm_num)
  have hi4 : (837794607/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1737139439/10000000000) := imul_nn (837794607/5000000000) (1737139439/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (657363231/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (140000897/500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (23818311/80000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3138542617/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp142 rp143 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9137905635432142723/409600000000000000) := imul_nn (365342406122328909/16384000000000000) (9137905635432142723/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3628081/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7075/2048) (5681/1048576) (by norm_num) hx5
  have hc5r : (-9530831859/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1187166001/1250000000) := cos_encl2 _ (7075/2048) (isub (-9530831859/10000000000) (-1187166001/1250000000) (imul_py (-9514149751/10000000000) (-2378502529/2500000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-4170527/2500000000) (4170527/2500000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-626132371/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3027524689/10000000000) := sin_encl2 _ (7075/2048) (iadd (-626132371/2000000000) (-3027524689/10000000000) (imul_py (-769778967/2500000000) (-769767669/2500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-51545987/10000000000) (51545987/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9530831859/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1187166001/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-626132371/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3027524689/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-256533371/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-807799249/2000000000) := imul_px (-256533371/625000000) (-807799249/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1348246199/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-643768481/5000000000) := imul_px (-1348246199/10000000000) (-643768481/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-368770253/2500000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-247795661/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (407260669/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (370201131/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp144 rp145 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20346145476882362053/819200000000000000) := imul_nn (406729399514556467/16384000000000000) (20346145476882362053/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6265097/1048576) (6277879/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (12249/2048) (6391/1048576) (by norm_num) hx6
  have hc6r : (9528437391/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9564897633/10000000000) := cos_encl2 _ (12249/2048) (isub (9528437391/10000000000) (9564897633/10000000000) (imul_nn (190931577/200000000) (4773378087/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-18141459/10000000000) (18141459/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1517334541/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2918240123/10000000000) := sin_encl2 _ (12249/2048) (iadd (-1517334541/5000000000) (-2918240123/10000000000) (imul_py (-1488241123/5000000000) (-2976426959/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-14546709/2500000000) (14546709/2500000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528437391/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9564897633/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1517334541/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2918240123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3678143593/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3744268001/10000000000) := imul_nn (3678143593/10000000000) (3744268001/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1187949393/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-14081147/125000000) := imul_px (-1187949393/10000000000) (-14081147/125000000) hp6 hs6 (by norm_num)
  have hS6 : (2203062581/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (78290303/312500000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (441093283/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (144902779/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp146 rp147 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27620735133241023627/1024000000000000000) := imul_nn (441721603835344033/16384000000000000) (27620735133241023627/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1916095/1048576) (1930049/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (939/512) (6977/1048576) (by norm_num) hx7
  have hc7r : (-66646201/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-253729713/1000000000) := cos_encl2 _ (939/512) (isub (-66646201/250000000) (-253729713/1000000000) (imul_py (-2601601381/10000000000) (-2601543789/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-64246659/10000000000) (64246659/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (301191581/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9672965333/10000000000) := sin_encl2 _ (939/512) (iadd (301191581/312500000) (9672965333/10000000000) (imul_nn (9655441091/10000000000) (4827827417/5000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-17310499/10000000000) (17310499/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-66646201/250000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-253729713/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (301191581/312500000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9672965333/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-12033433/125000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-902428459/10000000000) := imul_px (-12033433/125000000) (-902428459/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (685589657/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3493041717/10000000000) := imul_nn (685589657/2000000000) (3493041717/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (1240387941/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1602861237/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (120907549/312500000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1054388903/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp148 rp149 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118064452412006636879/4096000000000000000) := imul_nn (472033229961110527/16384000000000000) (118064452412006636879/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3856187/1048576) (3870917/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3773/1024) (7365/1048576) (by norm_num) hx8
  have hc8r : (-2149507691/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4262618617/5000000000) := cos_encl2 _ (3773/1024) (isub (-2149507691/2500000000) (-4262618617/5000000000) (imul_py (-2140434899/2500000000) (-4280764201/5000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-1134099/312500000) (1134099/312500000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5227012769/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1276653307/2500000000) := sin_encl2 _ (3773/1024) (iadd (-5227012769/10000000000) (-1276653307/2500000000) (imul_py (-206675069/400000000) (-645843659/1250000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-15034011/2500000000) (15034011/2500000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2149507691/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4262618617/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5227012769/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-1276653307/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1447631551/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2824487997/10000000000) := imul_px (-1447631551/5000000000) (-2824487997/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-880060657/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-845933513/5000000000) := imul_px (-880060657/5000000000) (-845933513/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1654875161/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-30540669/250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1054460127/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1262844293/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp150 rp151 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124751819827469151247/4096000000000000000) := imul_nn (124692494763777367/4096000000000000) (124751819827469151247/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5567453/1048576) (5582883/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10889/2048) (7715/1048576) (by norm_num) hx9
  have hc9r : (5622862297/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (574409029/1000000000) := cos_encl2 _ (10889/2048) (isub (5622862297/10000000000) (574409029/1000000000) (imul_nn (2841699687/5000000000) (5683553213/10000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-60537077/10000000000) (60537077/10000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269649507/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-511612013/625000000) := sin_encl2 _ (10889/2048) (iadd (-8269649507/10000000000) (-511612013/625000000) (imul_py (-822783221/1000000000) (-1645521901/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-41817297/10000000000) (41817297/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (5622862297/10000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (574409029/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269649507/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-511612013/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (874955309/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (909295727/5000000000) := imul_nn (874955309/5000000000) (909295727/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2618188983/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-636882247/2500000000) := imul_px (-2618188983/10000000000) (-636882247/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (95035457/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (298482347/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-509268729/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-10920201/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp152 rp153 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65366936912486797413/2048000000000000000) := imul_nn (52268681610943597/1638400000000000) (65366936912486797413/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (254983/524288) (263161/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (253/512) (4089/524288) (by norm_num) hx10
  have hc10r : (4383254483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (69068403/78125000) := cos_encl2 _ (253/512) (isub (4383254483/5000000000) (69068403/78125000) (imul_nn (4401749199/5000000000) (1100470769/1250000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-4623679/1250000000) (4623679/1250000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (4673946403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (481141441/1000000000) := sin_encl2 _ (253/512) (iadd (4673946403/10000000000) (481141441/1000000000) (imul_nn (1185652071/2500000000) (4742752529/10000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-68661881/10000000000) (68661881/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4383254483/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (69068403/78125000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (4673946403/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (481141441/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2579742877/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2648817941/10000000000) := imul_nn (2579742877/10000000000) (2648817941/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1375414089/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (45049037/312500000) := imul_nn (1375414089/10000000000) (45049037/312500000) hp10 hs10 (by norm_num)
  have hS10 : (1337389167/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (649156527/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (10826817/125000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (709864391/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp154 rp155 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136145299903723755351/4096000000000000000) := imul_nn (272161113462508759/8192000000000000) (136145299903723755351/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (238947/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3717/2048) (1059/131072) (by norm_num) hx11
  have hc11r : (-2495667711/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338790309/10000000000) := cos_encl2 _ (3717/2048) (isub (-2495667711/10000000000) (-2338790309/10000000000) (imul_py (-120863423/500000000) (-60429739/250000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-78399251/10000000000) (78399251/10000000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4841798131/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30384293/31250000) := sin_encl2 _ (3717/2048) (iadd (4841798131/5000000000) (30384293/31250000) (imul_nn (9703126653/10000000000) (9703443369/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-19530391/10000000000) (19530391/10000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2495667711/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338790309/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4841798131/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (30384293/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-711349409/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-65426123/1000000000) := imul_px (-711349409/10000000000) (-65426123/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (1354461231/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1385687607/5000000000) := imul_nn (1354461231/5000000000) (1385687607/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (78537157/400000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (518304281/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1787533911/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1047775999/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp156 rp157 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141085544855063977861/4096000000000000000) := imul_nn (564073809501663301/16384000000000000) (141085544855063977861/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (197409/65536) (198495/65536) hx12r (by norm_num)
  have hd12 := dtrig _ (3093/1024) (543/65536) (by norm_num) hx12
  have hc12r : (-1987357969/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9916433077/10000000000) := cos_encl2 _ (3093/1024) (isub (-1987357969/2000000000) (-9916433077/10000000000) (imul_py (-992678183/1000000000) (-2481610273/2500000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-2001603/2000000000) (2001603/2000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1125601727/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1290140337/10000000000) := sin_encl2 _ (3093/1024) (iadd (1125601727/10000000000) (1290140337/10000000000) (imul_nn (1207850301/10000000000) (1207891763/10000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-41124287/5000000000) (41124287/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1987357969/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9916433077/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1125601727/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (1290140337/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-54124311/200000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2648745241/10000000000) := imul_px (-54124311/200000000) (-2648745241/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (300655709/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (351360741/10000000000) := imul_nn (300655709/10000000000) (351360741/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-5942293/80000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-14305959/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3875723531/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4542464737/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp158 rp159 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14563012966864438811/409600000000000000) := imul_nn (582243504143555973/16384000000000000) (14563012966864438811/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2160797/524288) (2169699/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (4229/1024) (4451/524288) (by norm_num) hx13
  have hc13r : (-2786040439/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-678761433/1250000000) := cos_encl2 _ (4229/1024) (isub (-2786040439/5000000000) (-678761433/1250000000) (imul_py (-2750592647/5000000000) (-687623381/1250000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-2215487/312500000) (2215487/312500000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8397568757/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2075965499/2500000000) := sin_encl2 _ (4229/1024) (iadd (-8397568757/10000000000) (-2075965499/2500000000) (imul_py (-4175432923/5000000000) (-8350564907/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-46702911/10000000000) (46702911/10000000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2786040439/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-678761433/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8397568757/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-2075965499/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1455251229/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1390031143/10000000000) := imul_px (-1455251229/10000000000) (-1390031143/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2193179267/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-42513563/200000000) := imul_px (-2193179267/10000000000) (-42513563/200000000) hp13 hs13 (by norm_num)
  have hS13 : (-1099018927/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1447254979/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (210318033/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2416786587/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp160 rp161 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18729719750452032763/512000000000000000) := imul_nn (7488325172780633/204800000000000) (18729719750452032763/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5397977/1048576) (5416487/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10561/2048) (9255/1048576) (by norm_num) hx14
  have hc14r : (4218845739/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (875679209/2000000000) := cos_encl2 _ (10561/2048) (isub (4218845739/10000000000) (875679209/2000000000) (imul_nn (4298537171/10000000000) (4298704613/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-9961429/1250000000) (9961429/1250000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-2266711799/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2247653143/2500000000) := sin_encl2 _ (10561/2048) (iadd (-2266711799/2500000000) (-2247653143/2500000000) (imul_py (-9028905729/10000000000) (-9028554039/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-37941467/10000000000) (37941467/10000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4218845739/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (875679209/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-2266711799/2500000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2247653143/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1038276077/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (68749403/625000000) := imul_nn (1038276077/10000000000) (68749403/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-142367279/625000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2212628413/10000000000) := imul_px (-142367279/625000000) (-2212628413/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1159761777/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-347264531/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-2976661/50000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (102079087/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp162 rp163 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (600605336984495843/16000000000000000) := imul_nn (614727395649988517/16384000000000000) (600605336984495843/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (1600041/262144) (1604823/262144) hx15r (by norm_num)
  have hd15 := dtrig _ (12519/2048) (2391/262144) (by norm_num) hx15
  have hc15r : (9839306917/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1974129887/2000000000) := cos_encl2 _ (12519/2048) (isub (9839306917/10000000000) (1974129887/2000000000) (imul_nn (1231846651/1250000000) (1231897893/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-15466291/10000000000) (15466291/10000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-357115747/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-401432777/2500000000) := sin_encl2 _ (12519/2048) (iadd (-357115747/2000000000) (-401432777/2500000000) (imul_py (-1695690189/10000000000) (-847809827/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-44944273/5000000000) (44944273/5000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839306917/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (1974129887/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-357115747/2000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-401432777/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (583587221/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2391859901/10000000000) := imul_nn (583587221/2500000000) (2391859901/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-432682187/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-7619107/200000000) := imul_px (-432682187/10000000000) (-7619107/200000000) hp15 hs15 (by norm_num)
  have hS15 : (1174587107/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (204459537/1000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1028014387/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-22099647/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp164 rp165 h1 h2
  have hx16r : (314688819974108567/8192000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39354817470664715313/1024000000000000000) := imul_nn (314688819974108567/8192000000000000) (39354817470664715313/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (374817/524288) (384479/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1483/2048) (4831/524288) (by norm_num) hx16
  have hc16r : (3714729171/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3775931493/5000000000) := cos_encl2 _ (1483/2048) (isub (3714729171/5000000000) (3775931493/5000000000) (imul_nn (7490501661/10000000000) (7490819667/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-61043319/10000000000) (61043319/10000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6555468599/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6693796677/10000000000) := sin_encl2 _ (1483/2048) (iadd (6555468599/10000000000) (6693796677/10000000000) (imul_nn (3312246009/5000000000) (3312386629/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-69023419/10000000000) (69023419/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3714729171/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3775931493/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6555468599/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6693796677/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1703209627/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (884591659/5000000000) := imul_nn (1703209627/10000000000) (884591659/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1502846737/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (392040793/2500000000) := imul_nn (1502846737/10000000000) (392040793/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1438898367/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (14897573/39062500) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (9496647/200000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (347841499/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp166 rp167 h1 h2
  have hx17r : (160784857275136913/4096000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (160861354035530591247/4096000000000000000) := imul_nn (160784857275136913/4096000000000000) (160861354035530591247/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1630535/1048576) (1650361/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (801/512) (9913/1048576) (by norm_num) hx17
  have hc17r : (-31107077/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (157967427/10000000000) := cos_encl2 _ (801/512) (isub (-31107077/10000000000) (157967427/10000000000) (imul_nn (63428757/10000000000) (63431593/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-47267917/5000000000) (47267917/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (999875229/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1250049811/1250000000) := sin_encl2 _ (801/512) (iadd (999875229/1000000000) (1250049811/1250000000) (imul_nn (4999675979/5000000000) (499989941/500000000) pt45.2 hd17.1 (by norm_num)) (imul_px (-149917/2500000000) (149917/2500000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-31107077/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (157967427/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (999875229/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1250049811/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-882483/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (35851281/10000000000) := imul_px (-882483/1250000000) (35851281/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2219573447/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (283703337/1250000000) := imul_nn (2219573447/10000000000) (283703337/1250000000) hp17 hs17 (by norm_num)
  have hS17 : (287073687/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3849629969/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2694405797/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (915248173/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have e1 := imul_py (-1834589283/10000000000) (-1345657907/10000000000) hM hS17 (by norm_num)
  have e2 := imul_nn (9332734923/2500000000) (10149422953/2000000000) hT hI17 (by norm_num)
  have e3 := icmul (-15002211/1250000000) (609471777/10000000000) (((17:ℕ)):ℝ) (by positivity) hr17 (by norm_num)
  have hPR : (35376332721/10000000000) ≤ PRe 17 σ t ∧ PRe 17 σ t ≤ (10002185727/2000000000) := iadd (35376332721/10000000000) (10002185727/2000000000) (iadd (35496350409/10000000000) (24700728429/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (621468801/156250000) (13340481003/2500000000) hT hS17 (by norm_num)
  have f2 := imul_py (-174469183/1000000000) (-1263002717/10000000000) hM hI17 (by norm_num)
  have f3 := icmul (37732748599/10000000000) (4822956729/1250000000) (((17:ℕ)):ℝ) (by positivity) hi17 (by norm_num)
  have hPI : (2453352149/10000000000) ≤ PIm 17 σ t ∧ PIm 17 σ t ≤ (17373867243/10000000000) := isub (2453352149/10000000000) (17373867243/10000000000) (isub (41037005981/10000000000) (27553307921/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (-17085377/10000000000) (3364467/10000000000) hM hr17 (by norm_num)
  have u2 := imul_nn (30752146757/10000000000) (31460594463/10000000000) hT hi17 (by norm_num)
  have hY := iadd (1536753069/500000000) (3146395893/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-6116301/625000000) (496955123/10000000000) hT hr17 (by norm_num)
  have v2 := imul_py (-1081618973/10000000000) (-1040425053/10000000000) hM hi17 (by norm_num)
  have hYI := isub (942564237/10000000000) (98660881/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-961981797517/5000000000) (-76882338047/400000000) hm hsq (by norm_num)
  have hwi := imul_nn (3247261047/5000000000) (8663482667/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (-1724413987/2500000000) (1358292133/10000000000) hw hr17 (by norm_num)
  have g2 := imul_nn (1441506879/10000000000) (393257431/2000000000) hwi hi17 (by norm_num)
  have hZ := iadd (-5456149069/10000000000) (415572411/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-6116301/10000000000) (1941231/625000000) hwi hr17 (by norm_num)
  have g4 := imul_py (-436667913743/10000000000) (-21330749509/500000000) hw hi17 (by norm_num)
  have hZI := isub (426608873879/10000000000) (436698973439/10000000000) g3 g4 (by norm_num)
  have hPR2 : (19617607427/10000000000) ≤ PRe2 17 σ t ∧ PRe2 17 σ t ≤ (34659694903/10000000000) := PRe2_encl 17 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (375528507/1000000000) ≤ PIm2 17 σ t ∧ PIm2 17 σ t ≤ (297551037/156250000) := PIm2_encl 17 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (19617607427/10000000000)^2 ≤ PRe2 17 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (375528507/1000000000)^2 ≤ PIm2 17 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 17 σ t (67/128) (17/32) (56777/4096) (1903825/8388608) (19617607427/10000000000) (375528507/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp17.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (56777/4096) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56777/4096) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp136 rp137 h1 h2
  have hx2r : (19677408735299568939/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (19677408735299568939/2048000000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3486307/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (3407/1024) (2461/1048576) (by norm_num) hx2
  have hc2r : (-2458167169/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9823981539/10000000000) := cos_encl2 _ (3407/1024) (isub (-2458167169/2500000000) (-9823981539/10000000000) (imul_py (-9828338643/10000000000) (-2457077893/2500000000) pt51.1 hd2.1 (by norm_num)) (imul_nx (-4330033/10000000000) (4330033/10000000000) pt51.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1867995091/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-455463983/2500000000) := sin_encl2 _ (3407/1024) (iadd (-1867995091/10000000000) (-455463983/2500000000) (imul_py (-1844928053/10000000000) (-184492297/1000000000) pt51.2 hd2.1 (by norm_num)) (imul_nx (-11533519/5000000000) (11533519/5000000000) pt51.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2458167169/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9823981539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1867995091/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-455463983/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1368141763/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6797751097/10000000000) := imul_px (-1368141763/2000000000) (-6797751097/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-649793607/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1260641941/10000000000) := imul_px (-649793607/5000000000) (-1260641941/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (631858237/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3202248903/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-649793607/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1260641941/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp138 rp139 h1 h2
  have hx3r : (31187954956828182653/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (31187954956828182653/2048000000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2790981/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5459/2048) (4027/1048576) (by norm_num) hx3
  have hc3r : (-1113206289/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8870384341/10000000000) := cos_encl2 _ (5459/2048) (isub (-1113206289/1250000000) (-8870384341/10000000000) (imul_py (-88880501/100000000) (-8887984553/10000000000) pt52.1 hd3.1 (by norm_num)) (imul_px (-4400053/2500000000) (4400053/2500000000) pt52.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687719/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4616989679/10000000000) := sin_encl2 _ (5459/2048) (iadd (4548687719/10000000000) (4616989679/10000000000) (imul_nn (22914109/50000000) (2291427799/5000000000) pt52.2 hd3.1 (by norm_num)) (imul_nx (-34134081/10000000000) (34134081/10000000000) pt52.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1113206289/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8870384341/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687719/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4616989679/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-626372419/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4948478227/10000000000) := imul_px (-626372419/1250000000) (-4948478227/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (634388581/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (649465203/2500000000) := imul_nn (634388581/2500000000) (649465203/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-1851688167/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-436557331/2500000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (123796711/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1337218871/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp140 rp141 h1 h2
  have hx4r : (39354817470625539183/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (39354817470625539183/2048000000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (384179/1048576) (394061/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (95/256) (4941/1048576) (by norm_num) hx4
  have hc4r : (9302121509/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9336400451/10000000000) := cos_encl2 _ (95/256) (isub (9302121509/10000000000) (9336400451/10000000000) (imul_nn (291225289/312500000) (1164914089/1250000000) pt53.1 hd4.1 (by norm_num)) (imul_px (-17087739/10000000000) (17087739/10000000000) pt53.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (716479129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (458782883/1250000000) := sin_encl2 _ (95/256) (iadd (716479129/2000000000) (458782883/1250000000) (imul_nn (453288653/1250000000) (725269897/2000000000) pt53.2 hd4.1 (by norm_num)) (imul_px (-43913579/10000000000) (43913579/10000000000) pt53.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9302121509/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9336400451/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (716479129/2000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (458782883/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1113467407/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4518963317/10000000000) := imul_nn (1113467407/2500000000) (4518963317/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (107203523/625000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1776464521/10000000000) := imul_nn (107203523/625000000) (1776464521/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2602181461/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2772733993/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1476611739/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (48651303/156250000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp142 rp143 h1 h2
  have hx5r : (91379056354217922759/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (91379056354217922759/4096000000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (906961/262144) (909871/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (7097/2048) (1455/262144) (by norm_num) hx5
  have hc5r : (-9498181557/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9462722433/10000000000) := cos_encl2 _ (7097/2048) (isub (-9498181557/10000000000) (-9462722433/10000000000) (imul_py (-2370131253/2500000000) (-4740189489/5000000000) pt54.1 hd5.1 (by norm_num)) (imul_nx (-3531309/2000000000) (3531309/2000000000) pt54.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-808439897/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1564234733/5000000000) := sin_encl2 _ (7097/2048) (iadd (-808439897/2500000000) (-1564234733/5000000000) (imul_py (-795284757/2500000000) (-1590545013/5000000000) pt54.2 hd5.1 (by norm_num)) (imul_nx (-657757/125000000) (657757/125000000) pt54.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9498181557/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9462722433/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-808439897/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1564234733/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2045236403/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2012139643/5000000000) := imul_px (-2045236403/5000000000) (-2012139643/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-348161529/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-266093293/2000000000) := imul_px (-348161529/2500000000) (-266093293/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-297658269/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1251545293/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (780288681/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1783216927/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp144 rp145 h1 h2
  have hx6r : (101730727384308249017/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (101730727384308249017/4096000000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (392367/65536) (393169/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6137/1024) (401/65536) (by norm_num) hx6
  have hc6r : (1912940121/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799938011/5000000000) := cos_encl2 _ (6137/1024) (isub (1912940121/2000000000) (4799938011/5000000000) (imul_nn (9582198623/10000000000) (2395594501/2500000000) pt55.1 hd6.1 (by norm_num)) (imul_nx (-8749009/5000000000) (8749009/5000000000) pt55.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-2918358237/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1400519941/5000000000) := sin_encl2 _ (6137/1024) (iadd (-2918358237/10000000000) (-1400519941/5000000000) (imul_py (-2859725827/10000000000) (-714918073/2500000000) pt55.2 hd6.1 (by norm_num)) (imul_px (-5863241/1000000000) (5863241/1000000000) pt55.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (1912940121/2000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799938011/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-2918358237/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1400519941/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (923035457/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (469745077/1250000000) := imul_nn (923035457/2500000000) (469745077/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-1142418433/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-67578151/625000000) := imul_px (-1142418433/10000000000) (-67578151/625000000) hp6 hs6 (by norm_num)
  have hS6 : (2203850483/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2506415323/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (418158929/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (701966511/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp146 rp147 h1 h2
  have hx7r : (110482940532860476483/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (110482940532860476483/4096000000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (241255/131072) (242969/131072) hx7r (by norm_num)
  have hd7 := dtrig _ (3783/2048) (857/131072) (by norm_num) hx7
  have hc7r : (-2791570551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2665706799/10000000000) := cos_encl2 _ (3783/2048) (isub (-2791570551/10000000000) (-2665706799/10000000000) (imul_py (-2728667839/10000000000) (-2728609511/10000000000) pt56.1 hd7.1 (by norm_num)) (imul_px (-7862839/1250000000) (7862839/1250000000) pt56.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2400617883/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (9638359371/10000000000) := sin_encl2 _ (3783/2048) (iadd (2400617883/2500000000) (9638359371/10000000000) (imul_nn (962031263/1000000000) (9620518273/10000000000) pt56.2 hd7.1 (by norm_num)) (imul_nx (-8920549/5000000000) (8920549/5000000000) pt56.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-2791570551/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2665706799/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2400617883/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (9638359371/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1008074779/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-948099319/10000000000) := imul_px (-1008074779/10000000000) (-948099319/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (853816399/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (139221801/400000000) := imul_nn (853816399/2500000000) (139221801/400000000) hp7 hs7 (by norm_num)
  have hS7 : (149471963/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (389579001/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (153336981/400000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (261406971/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp148 rp149 h1 h2
  have hx8r : (118064452411902962077/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (118064452411902962077/4096000000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1935243/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (3787/1024) (3701/524288) (by norm_num) hx8
  have hc8r : (-852759709/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8452792841/10000000000) := cos_encl2 _ (3787/1024) (isub (-852759709/1000000000) (-8452792841/10000000000) (imul_py (-132660949/156250000) (-1698017839/2000000000) pt57.1 hd8.1 (by norm_num)) (imul_nx (-18648177/5000000000) (18648177/5000000000) pt57.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671689541/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5223379723/10000000000) := sin_encl2 _ (3787/1024) (iadd (-2671689541/5000000000) (-5223379723/10000000000) (imul_py (-5283445223/10000000000) (-2641656791/5000000000) pt57.2 hd8.1 (by norm_num)) (imul_nx (-59933859/10000000000) (59933859/10000000000) pt57.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-852759709/1000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8452792841/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671689541/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5223379723/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-358943197/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-700121629/2500000000) := imul_px (-358943197/1250000000) (-700121629/2500000000) hp8 hc8 (by norm_num)
  have hi8 : (-359861199/2000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1730552819/10000000000) := imul_px (-359861199/2000000000) (-1730552819/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-104735617/625000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-77635657/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (203411853/1000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2451958717/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp150 rp151 h1 h2
  have hx9r : (31187954956841354917/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (31187954956841354917/1024000000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5582873/1048576) (5598183/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (10919/2048) (7655/1048576) (by norm_num) hx9
  have hc9r : (574385731/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862916081/10000000000) := cos_encl2 _ (10919/2048) (isub (574385731/1000000000) (5862916081/10000000000) (imul_nn (580330937/1000000000) (5803464021/10000000000) pt58.1 hd9.1 (by norm_num)) (imul_nx (-2972603/500000000) (2972603/500000000) pt58.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-4093032377/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101112791/10000000000) := sin_encl2 _ (10919/2048) (iadd (-4093032377/5000000000) (-8101112791/10000000000) (imul_py (-8143697279/10000000000) (-4071740133/5000000000) pt58.2 hd9.1 (by norm_num)) (imul_px (-1694699/400000000) (1694699/400000000) pt58.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (574385731/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862916081/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-4093032377/5000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101112791/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (893782949/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1856211957/10000000000) := imul_nn (893782949/5000000000) (1856211957/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2591725869/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2521175611/10000000000) := imul_px (-2591725869/10000000000) (-2521175611/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (55898013/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (122808289/2000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-557607339/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-34608447/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp152 rp153 h1 h2
  have hx10r : (13073387382486980647/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (13073387382486980647/409600000000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (525881/1048576) (542151/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (1043/2048) (8135/1048576) (by norm_num) hx10
  have hc10r : (8692883349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4384397589/5000000000) := cos_encl2 _ (1043/2048) (isub (8692883349/10000000000) (4384397589/5000000000) (imul_nn (4365353943/5000000000) (8730970641/10000000000) pt59.1 hd10.1 (by norm_num)) (imul_px (-37824537/10000000000) (37824537/10000000000) pt59.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (1201895357/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (98864007/200000000) := sin_encl2 _ (1043/2048) (iadd (1201895357/2500000000) (98864007/200000000) (imul_nn (2437658763/5000000000) (1218866063/2500000000) pt59.2 hd10.1 (by norm_num)) (imul_px (-33868049/5000000000) (33868049/5000000000) pt59.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8692883349/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4384397589/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (1201895357/2500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (98864007/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (31975961/125000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (525451513/2000000000) := imul_nn (31975961/125000000) (525451513/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (1414739207/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1481054153/10000000000) := imul_nn (1414739207/10000000000) (1481054153/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1334936453/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (324129901/1000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (214282967/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1411837259/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp154 rp155 h1 h2
  have hx11r : (68072649951809955109/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (68072649951809955109/2048000000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (119449/65536) (120487/65536) hx11r (by norm_num)
  have hd11 := dtrig _ (3749/2048) (519/65536) (by norm_num) hx11
  have hc11r : (-1322559817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-155747929/625000000) := cos_encl2 _ (3749/2048) (isub (-1322559817/5000000000) (-155747929/625000000) (imul_py (-1284291761/5000000000) (-40132859/156250000) pt60.1 hd11.1 (by norm_num)) (imul_px (-4783507/625000000) (4783507/625000000) pt60.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (1928769227/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9684832021/10000000000) := sin_encl2 _ (3749/2048) (iadd (1928769227/2000000000) (9684832021/10000000000) (imul_nn (9664187549/10000000000) (9664490607/10000000000) pt60.2 hd11.1 (by norm_num)) (imul_nx (-10170707/5000000000) (10170707/5000000000) pt60.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1322559817/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-155747929/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (1928769227/2000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9684832021/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-188487061/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-139422273/2000000000) := imul_px (-188487061/2500000000) (-139422273/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (21582421/80000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2760503533/10000000000) := imul_nn (21582421/80000000) (2760503533/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (957962331/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (508837529/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3554934493/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (521542599/1250000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp156 rp157 h1 h2
  have hx12r : (141085544854960075951/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (141085544854960075951/4096000000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3175909/1048576) (3193371/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (1555/512) (8731/1048576) (by norm_num) hx12
  have hc12r : (-9954149873/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4968218541/5000000000) := cos_encl2 _ (1555/512) (isub (-9954149873/10000000000) (-4968218541/5000000000) (imul_py (-9945465861/10000000000) (-4972560547/5000000000) pt61.1 hd12.1 (by norm_num)) (imul_px (-2171003/2500000000) (2171003/2500000000) pt61.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (960085413/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (562872009/5000000000) := sin_encl2 _ (1555/512) (iadd (960085413/10000000000) (562872009/5000000000) (imul_nn (521448319/5000000000) (1042932793/10000000000) pt61.2 hd12.1 (by norm_num)) (imul_nx (-3312449/400000000) (3312449/400000000) pt61.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954149873/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-4968218541/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (960085413/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (562872009/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2710943433/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-663522111/2500000000) := imul_px (-2710943433/10000000000) (-663522111/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (641113/25000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (76647137/2500000000) := imul_nn (641113/25000000) (76647137/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-795018771/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-109900799/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3811379693/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (223946467/500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp158 rp159 h1 h2
  have hx13r : (145630129668540429423/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (145630129668540429423/4096000000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2169661/524288) (2178755/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (8493/2048) (4547/524288) (by norm_num) hx13
  have hc13r : (-5430903341/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1321060753/2500000000) := cos_encl2 _ (8493/2048) (isub (-5430903341/10000000000) (-1321060753/2500000000) (imul_py (-5357673923/10000000000) (-535747243/1000000000) pt62.1 hd13.1 (by norm_num)) (imul_nx (-36614709/5000000000) (36614709/5000000000) pt62.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8490121783/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8396873083/10000000000) := sin_encl2 _ (8493/2048) (iadd (-8490121783/10000000000) (-8396873083/10000000000) (imul_py (-527728513/625000000) (-4221669329/5000000000) pt62.2 hd13.1 (by norm_num)) (imul_nx (-1858623/400000000) (1858623/400000000) pt62.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5430903341/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1321060753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8490121783/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8396873083/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1418380123/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-33817397/250000000) := imul_px (-1418380123/10000000000) (-33817397/250000000) hp13 hc13 (by norm_num)
  have hi13 : (-2217351189/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2149487751/10000000000) := imul_px (-2217351189/10000000000) (-2149487751/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1106699447/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1462596679/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (199253563/1250000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2329441589/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp160 rp161 h1 h2
  have hx14r : (1872971975043903083/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (1872971975043903083/51200000000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5416475/1048576) (5434853/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10597/2048) (9189/1048576) (by norm_num) hx14
  have hc14r : (4378123673/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2267596159/5000000000) := cos_encl2 _ (10597/2048) (isub (4378123673/10000000000) (2267596159/5000000000) (imul_nn (445657243/1000000000) (4456743561/10000000000) pt63.1 hd14.1 (by norm_num)) (imul_nx (-78448757/10000000000) (78448757/10000000000) pt63.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8991007407/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2228137997/2500000000) := sin_encl2 _ (10597/2048) (iadd (-8991007407/10000000000) (-2228137997/2500000000) (imul_py (-4475975783/5000000000) (-8951607829/10000000000) pt63.2 hd14.1 (by norm_num)) (imul_px (-39055841/10000000000) (39055841/10000000000) pt63.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4378123673/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2267596159/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8991007407/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2228137997/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1077475061/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (113938259/1000000000) := imul_nn (1077475061/10000000000) (113938259/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-225882313/1000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-274177171/1250000000) := imul_px (-225882313/1000000000) (-274177171/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-1135923833/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-323214089/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-332397313/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (136024221/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp162 rp163 h1 h2
  have hx15r : (153754966267926863567/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (153754966267926863567/4096000000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6419281/1048576) (6438063/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (3139/512) (9391/1048576) (by norm_num) hx15
  have hc15r : (9870222257/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4948898877/5000000000) := cos_encl2 _ (3139/512) (isub (9870222257/10000000000) (4948898877/5000000000) (imul_nn (2470952951/2500000000) (9884208207/10000000000) pt64.1 hd15.1 (by norm_num)) (imul_nx (-13589547/10000000000) (13589547/10000000000) pt64.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-100368621/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1428792023/10000000000) := sin_encl2 _ (3139/512) (iadd (-100368621/625000000) (-1428792023/10000000000) (imul_py (-1517375407/10000000000) (-189664319/1250000000) pt64.2 hd15.1 (by norm_num)) (imul_px (-88522529/10000000000) (88522529/10000000000) pt64.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9870222257/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4948898877/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-100368621/625000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-1428792023/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (292710433/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2398438493/10000000000) := imul_nn (292710433/1250000000) (2398438493/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-19457093/500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-42372129/1250000000) := imul_px (-19457093/500000000) (-42372129/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (1205759631/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (518806101/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-526968243/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-202952811/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp164 rp165 h1 h2
  have hx16r : (78709634941277366117/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9843383111134959969/256000000000000000) := imul_nn (78709634941277366117/2048000000000000000) (9843383111134959969/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (48059/65536) (49285/65536) hx16r (by norm_num)
  have hd16 := dtrig _ (1521/2048) (613/65536) (by norm_num) hx16
  have hc16r : (3651519699/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (928733969/1250000000) := cos_encl2 _ (1521/2048) (isub (3651519699/5000000000) (928733969/1250000000) (imul_nn (7366294447/10000000000) (7366616703/10000000000) pt65.1 hd16.1 (by norm_num)) (imul_px (-63255049/10000000000) (63255049/10000000000) pt65.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (334670713/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3415759711/5000000000) := sin_encl2 _ (1521/2048) (iadd (334670713/500000000) (3415759711/5000000000) (imul_nn (1690579731/2500000000) (3381307379/5000000000) pt65.2 hd16.1 (by norm_num)) (imul_px (-8613083/1250000000) (8613083/1250000000) pt65.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3651519699/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (928733969/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (334670713/500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3415759711/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1674227977/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (217575537/1250000000) := imul_nn (1674227977/10000000000) (217575537/1250000000) hp16 hc16 (by norm_num)
  have hi16 : (1534470897/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (100026727/625000000) := imul_nn (1534470897/10000000000) (100026727/625000000) hp16 hs16 (by norm_num)
  have hS16 : (359998451/1250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (38158287/100000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (480534411/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1397474821/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp166 rp167 h1 h2
  have hx17r : (40215338508856601363/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40234462698955033311/1024000000000000000) := imul_nn (40215338508856601363/1024000000000000000) (40234462698955033311/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1650093/1048576) (1669715/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (1621/1024) (9811/1048576) (by norm_num) hx17
  have hc17r : (-43133967/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1784279/625000000) := cos_encl2 _ (1621/1024) (isub (-43133967/2000000000) (-1784279/625000000) (imul_py (-122111823/10000000000) (-30526619/2500000000) pt66.1 hd17.1 (by norm_num)) (imul_px (-23389503/2500000000) (23389503/2500000000) pt66.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9997674179/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (2500099237/2500000000) := sin_encl2 _ (1621/1024) (iadd (9997674179/10000000000) (2500099237/2500000000) (imul_nn (9998816719/10000000000) (1249906801/1250000000) pt66.2 hd17.1 (by norm_num)) (imul_nx (-57127/500000000) (57127/500000000) pt66.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-43133967/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-1784279/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9997674179/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (2500099237/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-12236763/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-6337331/10000000000) := imul_px (-12236763/2500000000) (-6337331/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2219334123/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1134813173/5000000000) := imul_nn (2219334123/10000000000) (1134813173/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (707760139/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3809491369/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1349934267/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3667101167/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp168 rp169 h1 h2
  have hx18r : (20513329662252141631/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2052308466694807453/51200000000000000) := imul_nn (20513329662252141631/512000000000000000) (2052308466694807453/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (1240429/524288) (1250451/524288) hx18r (by norm_num)
  have hd18 := dtrig _ (4865/2048) (5011/524288) (by norm_num) hx18
  have hc18r : (-7272437869/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7139574967/10000000000) := cos_encl2 _ (4865/2048) (isub (-7272437869/10000000000) (-7139574967/10000000000) (imul_py (-720617099/1000000000) (-3602920923/5000000000) pt67.1 hd18.1 (by norm_num)) (imul_px (-66266879/10000000000) (66266879/10000000000) pt67.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6864141233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7002207103/10000000000) := sin_encl2 _ (4865/2048) (iadd (6864141233/10000000000) (7002207103/10000000000) (imul_nn (6933015827/10000000000) (6933332509/10000000000) pt67.2 hd18.1 (by norm_num)) (imul_nx (-34437297/5000000000) (34437297/5000000000) pt67.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7272437869/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7139574967/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6864141233/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7002207103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1601856383/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1537476631/10000000000) := imul_px (-1601856383/10000000000) (-1537476631/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (739081583/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1542334269/10000000000) := imul_nn (739081583/5000000000) (1542334269/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1229184173/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1136007369/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (41780317/100000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1302358859/2500000000) := SI_step 17 hI17 hi18 (by norm_num)
  have e1 := imul_py (-33836157/312500000) (-576180081/10000000000) hM hS18 (by norm_num)
  have e2 := imul_nn (57914088337/10000000000) (722453053/100000000) hT hI18 (by norm_num)
  have e3 := icmul (-14416707447/5000000000) (-13837289679/5000000000) (((18:ℕ)):ℝ) (by positivity) hr18 (by norm_num)
  have hPR : (27997916419/10000000000) ≤ PRe 18 σ t ∧ PRe 18 σ t ≤ (43994545861/10000000000) := iadd (27997916419/10000000000) (43994545861/10000000000) (iadd (56831331313/10000000000) (71669125219/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (17038425241/10000000000) (1575433657/500000000) hT hS18 (by norm_num)
  have f2 := imul_py (-99304863/400000000) (-1958452359/10000000000) hM hI18 (by norm_num)
  have f3 := icmul (6651734247/2500000000) (13881008421/5000000000) (((18:ℕ)):ℝ) (by positivity) hi18 (by norm_num)
  have hPI : (-4382569621/5000000000) ≤ PIm 18 σ t ∧ PIm 18 σ t ≤ (7384357727/10000000000) := isub (-4382569621/5000000000) (7384357727/10000000000) (isub (23746097/12500000) (6798258943/2000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (72069217/1000000000) (763384683/10000000000) hM hr18 (by norm_num)
  have u2 := imul_nn (4097933109/2000000000) (10694672341/5000000000) hT hi18 (by norm_num)
  have hY := iadd (4242071543/2000000000) (4430545873/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-177718457/80000000) (-21311843427/10000000000) hT hr18 (by norm_num)
  have v2 := imul_py (-183754669/2500000000) (-86611123/1250000000) hM hi18 (by norm_num)
  have hYI := isub (-21521918141/10000000000) (-20576824751/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1925791482927/10000000000) (-120242841877/625000000) hm hsq (by norm_num)
  have hwi := imul_nn (6497611999/10000000000) (433380127/500000000) hT h2s (by norm_num)
  have g1 := imul_nx (295792895089/10000000000) (154242068963/5000000000) hw hr18 (by norm_num)
  have g2 := imul_nn (60028317/625000000) (1336834043/10000000000) hwi hi18 (by norm_num)
  have hZ := iadd (296753348161/10000000000) (309820971969/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-694212723/5000000000) (-49949633/500000000) hwi hr18 (by norm_num)
  have g4 := imul_py (-297021419907/10000000000) (-14219083187/500000000) hw hi18 (by norm_num)
  have hZI := isub (141496619147/5000000000) (296022427247/10000000000) g3 g4 (by norm_num)
  have hPR2 : (18295409829/10000000000) ≤ PRe2 18 σ t ∧ PRe2 18 σ t ≤ (8705930839/2500000000) := PRe2_encl 18 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2833427013/10000000000) ≤ PIm2 18 σ t ∧ PIm2 18 σ t ≤ (19515790999/10000000000) := PIm2_encl 18 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18295409829/10000000000)^2 ≤ PRe2 18 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2833427013/10000000000)^2 ≤ PIm2 18 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 18 σ t (67/128) (17/32) (14201/1024) (3695417/16777216) (18295409829/10000000000) (2833427013/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp18.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (56831/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (56831/4096) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp179 rp180 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19696123709226378527/2048000000000000000) := imul_nn (4921691555559278907/512000000000000000) (19696123709226378527/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (872683/262144) (874005/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6823/2048) (661/262144) (by norm_num) hx2
  have hc2r : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815344079/10000000000) := cos_encl2 _ (6823/2048) (isub (-9824897049/10000000000) (-9815344079/10000000000) (imul_py (-4910068087/5000000000) (-4910052477/5000000000) pt178.1 hd2.1 (by norm_num)) (imul_nx (-38087/80000000) (38087/80000000) pt178.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1863333417/10000000000) := sin_encl2 _ (6823/2048) (iadd (-1912862661/10000000000) (-1863333417/10000000000) (imul_py (-1888101041/10000000000) (-1888095037/10000000000) pt178.2 hd2.1 (by norm_num)) (imul_nx (-1238081/500000000) (1238081/500000000) pt178.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9815344079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1863333417/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3473626483/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1380602427/2000000000) := imul_px (-3473626483/5000000000) (-1380602427/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-676299239/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1310459733/10000000000) := imul_px (-676299239/5000000000) (-1310459733/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1526373517/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (619397573/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-676299239/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1310459733/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp182 rp183 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62435234977347882169/4096000000000000000) := imul_nn (7800696555681297389/512000000000000000) (62435234977347882169/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2798747/1048576) (2806629/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2737/1024) (3941/1048576) (by norm_num) hx3
  have hc3r : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2226083753/2500000000) := cos_encl2 _ (2737/1024) (isub (-446917823/500000000) (-2226083753/2500000000) (imul_py (-4460688621/5000000000) (-892131423/1000000000) pt181.1 hd3.1 (by norm_num)) (imul_px (-8489609/5000000000) (8489609/5000000000) pt181.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4551165613/10000000000) := sin_encl2 _ (2737/1024) (iadd (89681459/200000000) (4551165613/10000000000) (imul_nn (4517603327/10000000000) (1129408809/2500000000) pt181.2 hd3.1 (by norm_num)) (imul_nx (-33530377/10000000000) (33530377/10000000000) pt181.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2226083753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4551165613/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2580282007/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5096983897/10000000000) := imul_px (-2580282007/5000000000) (-5096983897/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (513351027/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2627617459/10000000000) := imul_nn (513351027/2000000000) (2627617459/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-105390849/500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-15624969/78125000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1214156657/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (658578863/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp185 rp186 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3939224741842752409/204800000000000000) := imul_nn (9843383111125161279/512000000000000000) (3939224741842752409/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (394053/1048576) (403643/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (779/2048) (4795/1048576) (by norm_num) hx4
  have hc4r : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9302246717/10000000000) := cos_encl2 _ (779/2048) (isub (9268194707/10000000000) (9302246717/10000000000) (imul_nn (928517217/1000000000) (4642634627/5000000000) pt184.1 hd4.1 (by norm_num)) (imul_px (-16977463/10000000000) (16977463/10000000000) pt184.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (375511097/1000000000) := sin_encl2 _ (779/2048) (iadd (3670151523/10000000000) (375511097/1000000000) (imul_nn (3712611837/10000000000) (116020333/312500000) pt184.2 hd4.1 (by norm_num)) (imul_px (-21230157/5000000000) (21230157/5000000000) pt184.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9302246717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (375511097/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4584177799/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1162781117/2500000000) := imul_nn (4584177799/10000000000) (1162781117/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (907653953/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1877555933/10000000000) := imul_nn (907653953/5000000000) (1877555933/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2476360819/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (662782109/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3029464563/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3194713659/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp188 rp189 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9146596600159291669/409600000000000000) := imul_nn (22855627794463404567/1024000000000000000) (9146596600159291669/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (909683/262144) (912525/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3559/1024) (1421/262144) (by norm_num) hx5
  have hc5r : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714749643/5000000000) := cos_encl2 _ (3559/1024) (isub (-4732589039/5000000000) (-4714749643/5000000000) (imul_py (-9447408083/10000000000) (-9447269281/10000000000) pt187.1 hd5.1 (by norm_num)) (imul_nx (-3553999/2000000000) (3553999/2000000000) pt187.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1613461459/5000000000) := sin_encl2 _ (3559/1024) (iadd (-1664696963/5000000000) (-1613461459/5000000000) (imul_py (-409772813/1250000000) (-163906717/500000000) pt187.2 hd5.1 (by norm_num)) (imul_nx (-25605711/5000000000) (25605711/5000000000) pt187.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714749643/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1613461459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4232957963/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4164307671/10000000000) := imul_px (-4232957963/10000000000) (-4164307671/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-744475403/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1425091561/10000000000) := imul_px (-744475403/5000000000) (-1425091561/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-219574643/1250000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-302635847/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1540513757/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (884811049/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp191 rp192 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20365496479150034659/819200000000000000) := imul_nn (25444776222494345321/1024000000000000000) (20365496479150034659/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (393931/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6149/1024) (395/65536) (by norm_num) hx6
  have hc6r : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9631789903/10000000000) := cos_encl2 _ (6149/1024) (isub (9598498821/10000000000) (9631789903/10000000000) (imul_nn (9615057037/10000000000) (9615231687/10000000000) pt190.1 hd6.1 (by norm_num)) (imul_nx (-2069777/1250000000) (2069777/1250000000) pt190.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268923551/1000000000) := sin_encl2 _ (6149/1024) (iadd (-1402595839/5000000000) (-268923551/1000000000) (imul_py (-549447709/2000000000) (-2747188643/10000000000) pt190.2 hd6.1 (by norm_num)) (imul_px (-57953133/10000000000) (57953133/10000000000) pt190.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9631789903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-268923551/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3864098653/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1966081527/5000000000) := imul_nn (3864098653/10000000000) (1966081527/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-286303771/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1082614219/10000000000) := imul_px (-286303771/2500000000) (-1082614219/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (2107501509/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2418983819/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (395298673/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (687007879/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp194 rp195 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27647004920253282381/1024000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (27647004920253282381/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (971733/524288) (978475/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3809/2048) (3371/524288) (by norm_num) hx7
  have hc7r : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2788892163/10000000000) := cos_encl2 _ (3809/2048) (isub (-116488369/400000000) (-2788892163/10000000000) (imul_py (-712645039/2500000000) (-178157577/625000000) pt193.1 hd7.1 (by norm_num)) (imul_px (-61629069/10000000000) (61629069/10000000000) pt193.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4801715473/5000000000) := sin_encl2 _ (3809/2048) (iadd (9566576223/10000000000) (4801715473/5000000000) (imul_nn (239622613/250000000) (9585102649/10000000000) pt193.2 hd7.1 (by norm_num)) (imul_nx (-18328297/10000000000) (18328297/10000000000) pt193.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2788892163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4801715473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1100712041/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-519099039/5000000000) := imul_px (-1100712041/10000000000) (-519099039/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3561271097/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3629757089/10000000000) := imul_nn (3561271097/10000000000) (3629757089/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (251697367/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1380785741/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (395656977/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (539595621/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp197 rp198 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118176742255257396137/4096000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (118176742255257396137/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3884785/1048576) (3899663/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3801/1024) (7439/1048576) (by norm_num) hx8
  have hc8r : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2094690077/2500000000) := cos_encl2 _ (3801/1024) (isub (-8455577653/10000000000) (-2094690077/2500000000) (imul_py (-2104318723/2500000000) (-8417063069/10000000000) pt196.1 hd8.1 (by norm_num)) (imul_nx (-38302761/10000000000) (38302761/10000000000) pt196.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5339174911/10000000000) := sin_encl2 _ (3801/1024) (iadd (-682342691/1250000000) (-5339174911/10000000000) (imul_py (-2699513077/5000000000) (-1079778057/2000000000) pt196.2 hd8.1 (by norm_num)) (imul_nx (-29857687/5000000000) (29857687/5000000000) pt196.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2094690077/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5339174911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1494749679/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2914601421/10000000000) := imul_px (-1494749679/5000000000) (-2914601421/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-482489339/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-185726363/1000000000) := imul_px (-482489339/2500000000) (-185726363/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-198270989/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-2396587/15625000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1013306207/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1229750669/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp200 rp201 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124870469954645355241/4096000000000000000) := imul_nn (7800696555684592021/256000000000000000) (124870469954645355241/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399515/262144) (1403429/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10949/2048) (1957/262144) (by norm_num) hx9
  have hc9r : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (747785509/1250000000) := cos_encl2 _ (10949/2048) (isub (2930905013/5000000000) (747785509/1250000000) (imul_nn (740245567/1250000000) (2961064781/5000000000) pt199.1 hd9.1 (by norm_num)) (imul_nx (-6015451/1000000000) (6015451/1000000000) pt199.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8013379547/10000000000) := sin_encl2 _ (10949/2048) (iadd (-506376611/625000000) (-8013379547/10000000000) (imul_py (-8057814931/10000000000) (-1007198799/1250000000) pt199.2 hd9.1 (by norm_num)) (imul_px (-8842169/2000000000) (8842169/2000000000) pt199.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (747785509/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8013379547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (480170291/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (997047821/5000000000) := imul_nn (480170291/2500000000) (997047821/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2700676547/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2625664613/10000000000) := imul_px (-2700676547/10000000000) (-2625664613/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-31014363/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (230139981/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-674064133/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-6646531/400000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp203 rp204 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65429106709997660739/2048000000000000000) := imul_nn (3269901090559515511/102400000000000000) (65429106709997660739/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (135449/262144) (139495/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (537/1024) (2023/262144) (by norm_num) hx10
  have hc10r : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (543425929/625000000) := cos_encl2 _ (537/1024) (isub (8617276831/10000000000) (543425929/625000000) (imul_nn (8655916969/10000000000) (4328087363/5000000000) pt202.1 hd10.1 (by norm_num)) (imul_px (-19320069/5000000000) (19320069/5000000000) pt202.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2536929889/5000000000) := sin_encl2 _ (537/1024) (iadd (988021797/2000000000) (2536929889/5000000000) (imul_nn (5006909833/10000000000) (500705893/1000000000) pt202.2 hd10.1 (by norm_num)) (imul_px (-4175053/625000000) (4175053/625000000) pt202.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (543425929/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2536929889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2676438717/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1374771579/5000000000) := imul_nn (2676438717/10000000000) (1374771579/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (383586927/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (200562011/1250000000) := imul_nn (383586927/2500000000) (200562011/1250000000) hp10 hs10 (by norm_num)
  have hS10 : (2614409991/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (40122789/125000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (34411343/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1438332813/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp206 rp207 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136274786248454915553/4096000000000000000) := imul_nn (17026255384498180117/512000000000000000) (136274786248454915553/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (963689/524288) (972183/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3781/2048) (4247/524288) (by norm_num) hx11
  have hc11r : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1320614817/5000000000) := cos_encl2 _ (3781/2048) (isub (-349653019/1250000000) (-1320614817/5000000000) (imul_py (-1359635751/5000000000) (-679795571/2500000000) pt205.1 hd11.1 (by norm_num)) (imul_px (-1559053/200000000) (1559053/200000000) pt205.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4822602943/5000000000) := sin_encl2 _ (3781/2048) (iadd (600052199/625000000) (4822602943/5000000000) (imul_nn (962286267/1000000000) (12028973/12500000) pt205.2 hd11.1 (by norm_num)) (imul_nx (-11013743/5000000000) (11013743/5000000000) pt205.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1320614817/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4822602943/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-843395157/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-781580431/10000000000) := imul_px (-843395157/10000000000) (-781580431/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2841034649/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (727035043/2500000000) := imul_nn (2841034649/10000000000) (727035043/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (885507417/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2428242689/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (231332389/625000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (869294597/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp209 rp210 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141219729814152578083/4096000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (141219729814152578083/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (99775/32768) (100321/32768) hx12r (by norm_num)
  have hd12 := dtrig _ (6253/2048) (273/32768) (by norm_num) hx12
  have hc12r : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1244160079/1250000000) := cos_encl2 _ (6253/2048) (isub (-1246041489/1250000000) (-1244160079/1250000000) (imul_py (-4980489561/5000000000) (-4980316711/5000000000) pt208.1 hd12.1 (by norm_num)) (imul_px (-735279/1000000000) (735279/1000000000) pt208.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30173067/312500000) := sin_encl2 _ (6253/2048) (iadd (31981269/400000000) (30173067/312500000) (imul_nn (882519619/10000000000) (3530201/40000000) pt208.2 hd12.1 (by norm_num)) (imul_nx (-41493947/5000000000) (41493947/5000000000) pt208.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1244160079/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30173067/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-359701411/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1409010613/5000000000) := imul_px (-359701411/1250000000) (-1409010613/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (22636731/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (139363511/5000000000) := imul_nn (22636731/1000000000) (139363511/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-553298227/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-389778537/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1963842767/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4625200007/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp212 rp213 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14576863693394735933/409600000000000000) := imul_nn (36424845825297966399/1024000000000000000) (14576863693394735933/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (544607/131072) (546849/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (8527/2048) (1121/131072) (by norm_num) hx13
  have hc13r : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-642950981/1250000000) := cos_encl2 _ (8527/2048) (isub (-5289729703/10000000000) (-642950981/1250000000) (imul_py (-5216764173/10000000000) (-2608286689/5000000000) pt211.1 hd13.1 (by norm_num)) (imul_nx (-7296553/1000000000) (7296553/1000000000) pt211.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697301131/2000000000) := sin_encl2 _ (8527/2048) (iadd (-1715210193/2000000000) (-1697301131/2000000000) (imul_py (-8531434321/10000000000) (-8531122299/10000000000) pt211.2 hd13.1 (by norm_num)) (imul_nx (-11154161/2500000000) (11154161/2500000000) pt211.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-642950981/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1697301131/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-573089/3906250) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1398277171/10000000000) := imul_px (-573089/3906250) (-1398277171/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2378569853/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2307035737/10000000000) := imul_px (-2378569853/10000000000) (-2307035737/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1286852147/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-447013927/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1549115681/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (231816427/1000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp215 rp216 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18747533387426941789/512000000000000000) := imul_nn (468465664223161979/12800000000000000) (18747533387426941789/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1358679/262144) (1363369/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10633/2048) (2345/262144) (by norm_num) hx14
  have hc14r : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (469277169/1000000000) := cos_encl2 _ (10633/2048) (isub (4533854629/10000000000) (469277169/1000000000) (imul_nn (2306610433/5000000000) (4613405453/10000000000) pt214.1 hd14.1 (by norm_num)) (imul_nx (-79366237/10000000000) (79366237/10000000000) pt214.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2207651841/2500000000) := sin_encl2 _ (10633/2048) (iadd (-1782700093/2000000000) (-2207651841/2500000000) (imul_py (-8872231407/10000000000) (-4435938211/5000000000) pt214.2 hd14.1 (by norm_num)) (imul_px (-20634529/5000000000) (20634529/5000000000) pt214.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (469277169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2207651841/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (5934979/50000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (627098333/5000000000) := imul_nn (5934979/50000000) (627098333/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-297779311/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2311916617/10000000000) := imul_px (-297779311/1250000000) (-2311916617/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-693354247/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-266929521/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-833118807/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (6247653/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp218 rp219 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (601176566323791029/16000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (601176566323791029/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6457233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12593/2048) (9617/1048576) (by norm_num) hx15
  have hc15r : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480570959/2500000000) := cos_encl2 _ (12593/2048) (isub (9897313771/10000000000) (2480570959/2500000000) (imul_nn (1981918081/2000000000) (4955003601/5000000000) pt217.1 hd15.1 (by norm_num)) (imul_nx (-6138317/5000000000) (6138317/5000000000) pt217.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2436757/19531250) := sin_encl2 _ (12593/2048) (iadd (-1429454867/10000000000) (-2436757/19531250) (imul_py (-10708523/80000000) (-334627269/2500000000) pt217.2 hd15.1 (by norm_num)) (imul_px (-22722373/2500000000) (22722373/2500000000) pt217.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2480570959/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2436757/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1250988249/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2561924123/10000000000) := imul_nn (1250988249/5000000000) (2561924123/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-369083869/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-315390109/10000000000) := imul_px (-369083869/10000000000) (-315390109/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (278817001/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2028065081/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-300550669/2500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-38642807/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp221 rp222 h1 h2
  have hx16r : (19686766222256897621/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39392247418414964439/1024000000000000000) := imul_nn (19686766222256897621/512000000000000000) (39392247418414964439/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (394053/524288) (403643/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (779/1024) (4795/524288) (by norm_num) hx16
  have hc16r : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1826575287/2500000000) := cos_encl2 _ (779/1024) (isub (448742873/625000000) (1826575287/2500000000) (imul_nn (7242942093/10000000000) (7243245023/10000000000) pt220.1 hd16.1 (by norm_num)) (imul_px (-504449/80000000) (504449/80000000) pt220.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (435052313/625000000) := sin_encl2 _ (779/1024) (iadd (1365611807/2000000000) (435052313/625000000) (imul_nn (6894303847/10000000000) (1723648049/2500000000) pt220.2 hd16.1 (by norm_num)) (imul_px (-16561203/2500000000) (16561203/2500000000) pt220.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1826575287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (435052313/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (109781737/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (913288079/5000000000) := imul_nn (109781737/625000000) (913288079/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1670435847/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (870105041/5000000000) := imul_nn (1670435847/10000000000) (870105041/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (717943949/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3854641239/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (468233171/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (715533813/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp224 rp225 h1 h2
  have hx17r : (10058615674732243619/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161014347556109675241/4096000000000000000) := imul_nn (10058615674732243619/256000000000000000) (161014347556109675241/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (834711/524288) (844649/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (205/128) (4969/524288) (by norm_num) hx17
  have hc17r : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-212868079/10000000000) := cos_encl2 _ (205/128) (isub (-804689/20000000) (-212868079/10000000000) (imul_py (-153806599/5000000000) (-307599381/10000000000) pt223.1 hd17.1 (by norm_num)) (imul_px (-47365651/5000000000) (47365651/5000000000) pt223.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998183027/10000000000) := sin_encl2 _ (205/128) (iadd (9757718/9765625) (9998183027/10000000000) (imul_nn (624676167/625000000) (9995267587/10000000000) pt223.2 hd17.1 (by norm_num)) (imul_nx (-36443/125000000) (36443/125000000) pt223.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-212868079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9998183027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-48791467/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-50497857/10000000000) := imul_px (-48791467/5000000000) (-50497857/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (94813597/400000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2424917019/10000000000) := imul_nn (94813597/400000000) (2424917019/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1387096431/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1902071691/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (354821637/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (771196929/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp227 rp228 h1 h2
  have hx18r : (5130771166733759503/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8213135868652390843/204800000000000000) := imul_nn (5130771166733759503/128000000000000000) (8213135868652390843/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (156301/65536) (157555/65536) hx18r (by norm_num)
  have hd18 := dtrig _ (613/256) (627/65536) (by norm_num) hx18
  have hc18r : (-925236981/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7271543731/10000000000) := cos_encl2 _ (613/256) (isub (-925236981/1250000000) (-7271543731/10000000000) (imul_py (-7336887681/10000000000) (-3668275949/5000000000) pt226.1 hd18.1 (by norm_num)) (imul_px (-65008167/10000000000) (65008167/10000000000) pt226.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6724351923/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (429065671/625000000) := sin_encl2 _ (613/256) (iadd (6724351923/10000000000) (429065671/625000000) (imul_nn (6794545841/10000000000) (3397428409/5000000000) pt226.2 hd18.1 (by norm_num)) (imul_nx (-35096959/5000000000) (35096959/5000000000) pt226.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-925236981/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7271543731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6724351923/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (429065671/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1744644583/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1675649919/10000000000) := imul_px (-1744644583/10000000000) (-1675649919/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (774777693/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (202263613/1250000000) := imul_nn (774777693/5000000000) (202263613/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (1029548279/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2128493463/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2194064241/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5474093549/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp230 rp231 h1 h2
  have hx19r : (41813977943129251299/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20916926453132359027/512000000000000000) := imul_nn (41813977943129251299/1024000000000000000) (20916926453132359027/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1643535/524288) (1653745/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (805/256) (5105/524288) (by norm_num) hx19
  have hc19r : (-2500060739/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999839329/2000000000) := cos_encl2 _ (805/256) (isub (-2500060739/2500000000) (-1999839329/2000000000) (imul_py (-1249994603/1250000000) (-9999482777/10000000000) pt229.1 hd19.1 (by norm_num)) (imul_nx (-71533/2500000000) (71533/2500000000) pt229.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2535113/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (67985201/10000000000) := sin_encl2 _ (805/256) (iadd (-2535113/200000000) (67985201/10000000000) (imul_py (-14692961/5000000000) (-29384527/10000000000) pt229.2 hd19.1 (by norm_num)) (imul_nx (-760701/78125000) (760701/78125000) pt229.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2500060739/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1999839329/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2535113/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (67985201/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1147107337/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1120902247/5000000000) := imul_px (-1147107337/5000000000) (-1120902247/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-29079761/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (7798443/5000000000) := imul_px (-29079761/10000000000) (7798443/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-252933279/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-113311031/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4359048721/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1097938087/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (55770273/10000000000) (316166599/5000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (60452002819/10000000000) (7616811453/1000000000) hT hI19 (by norm_num)
  have e3 := icmul (-21795039403/5000000000) (-21297142693/5000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (8458847143/5000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (17103081171/5000000000) := iadd (8458847143/5000000000) (17103081171/5000000000) (iadd (15126943273/2500000000) (4800027983/625000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-701877499/400000000) (-1571415967/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1372422609/5000000000) (-536367323/2500000000) hM hI19 (by norm_num)
  have f3 := icmul (-552515459/10000000000) (148170417/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-15697809017/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (172594471/1000000000) := isub (-15697809017/10000000000) (172594471/1000000000) (isub (-15401468183/10000000000) (1173429251/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1103388149/10000000000) (1147107337/10000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-80694917/2000000000) (108201493/5000000000) hT hi19 (by norm_num)
  have hY := iadd (174978391/2500000000) (1363510323/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-31831668491/10000000000) (-15544856259/5000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (-7798443/10000000000) (14539881/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-7961552093/2500000000) (-1243276563/400000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1927627564073/10000000000) (-60178771317/312500000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (541982651/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (431708927941/10000000000) (442239144351/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-6304291/10000000000) (3381297/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (8634052473/200000000) (27640157853/625000000) g1 g2 (by norm_num)
  have g3 := imul_px (-497369821/10000000000) (0) hwi hr19 (by norm_num)
  have g4 := imul_nx (-3006498737/10000000000) (5605494887/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-1525716177/2500000000) (3006498737/10000000000) g3 g4 (by norm_num)
  have hPR2 : (18129371683/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (35795865761/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-183618931/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (8831117647/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (18129371683/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 19 σ t (1/2) (65/128) (56831/4096) (15035/65536) (18129371683/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (56831/4096) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56831/4096) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp179 rp180 h1 h2
  have hx2r : (19696123709174662317/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (19696123709174662317/2048000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3496017/1048576) (3500975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6833/2048) (2479/1048576) (by norm_num) hx2
  have hc2r : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1961239081/2000000000) := cos_encl2 _ (6833/2048) (isub (-490768849/500000000) (-1961239081/2000000000) (imul_py (-4905399951/5000000000) (-9810772483/10000000000) pt232.1 hd2.1 (by norm_num)) (imul_nx (-2288539/5000000000) (2288539/5000000000) pt232.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956414263/5000000000) := sin_encl2 _ (6833/2048) (iadd (-979611257/5000000000) (-956414263/5000000000) (imul_py (-968014113/5000000000) (-968011407/5000000000) pt232.2 hd2.1 (by norm_num)) (imul_nx (-1449643/625000000) (1449643/625000000) pt232.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1961239081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-956414263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6940521259/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6896577983/10000000000) := imul_px (-6940521259/10000000000) (-6896577983/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1385379853/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-672634521/5000000000) := imul_px (-1385379853/10000000000) (-672634521/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3059478741/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3103422017/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1385379853/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-672634521/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp182 rp183 h1 h2
  have hx3r : (31217617488622196459/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (31217617488622196459/2048000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1403257/524288) (1407111/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5489/2048) (1927/524288) (by norm_num) hx3
  have hc3r : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8937801537/10000000000) := cos_encl2 _ (5489/2048) (isub (-1121323699/1250000000) (-8937801537/10000000000) (imul_py (-4477112903/5000000000) (-8954165323/10000000000) pt233.1 hd3.1 (by norm_num)) (imul_px (-8181893/5000000000) (8181893/5000000000) pt233.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4485083437/10000000000) := sin_encl2 _ (5489/2048) (iadd (4419231549/10000000000) (4485083437/10000000000) (imul_nn (556517807/1250000000) (445217253/1000000000) pt233.2 hd3.1 (by norm_num)) (imul_nx (-32910907/10000000000) (32910907/10000000000) pt233.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8937801537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4485083437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5179173827/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5116140671/10000000000) := imul_px (-5179173827/10000000000) (-5116140671/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2529638879/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1294732443/5000000000) := imul_nn (2529638879/10000000000) (1294732443/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1059847543/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1006359327/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (572129513/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (311048961/2500000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp185 rp186 h1 h2
  have hx4r : (39392247418375751049/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (39392247418375751049/2048000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (100909/262144) (103379/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (399/1024) (1235/262144) (by norm_num) hx4
  have hc4r : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4634161279/5000000000) := cos_encl2 _ (399/1024) (isub (4616214019/5000000000) (4634161279/5000000000) (imul_nn (9250323969/10000000000) (9250426627/10000000000) pt234.1 hd4.1 (by norm_num)) (imul_px (-17895931/10000000000) (17895931/10000000000) pt234.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3842212441/10000000000) := sin_encl2 _ (399/1024) (iadd (234688123/625000000) (3842212441/10000000000) (imul_nn (1899295063/5000000000) (3798632283/10000000000) pt234.2 hd4.1 (by norm_num)) (imul_px (-21790079/5000000000) (21790079/5000000000) pt234.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4634161279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3842212441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4566487107/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (289635149/625000000) := imul_nn (4566487107/10000000000) (289635149/625000000) hp4 hc4 (by norm_num)
  have hi4 : (1857280071/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1921106679/10000000000) := imul_nn (1857280071/10000000000) (1921106679/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2446792021/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (262144373/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (3001539097/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3165302523/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp188 rp189 h1 h2
  have hx5r : (91465966001489313777/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (91465966001489313777/4096000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3650093/1048576) (3661267/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1785/512) (5587/1048576) (by norm_num) hx5
  have hc5r : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9393508769/10000000000) := cos_encl2 _ (1785/512) (isub (-4714827641/5000000000) (-9393508769/10000000000) (imul_py (-1176456103/1250000000) (-9411515227/10000000000) pt235.1 hd5.1 (by norm_num)) (imul_nx (-9003229/5000000000) (9003229/5000000000) pt235.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832320581/2500000000) := sin_encl2 _ (1785/512) (iadd (-1714812093/5000000000) (-832320581/2500000000) (imul_py (-3379477241/10000000000) (-3379429269/10000000000) pt235.2 hd5.1 (by norm_num)) (imul_nx (-10029389/2000000000) (10029389/2000000000) pt235.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9393508769/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-832320581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4217071679/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-207420667/500000000) := imul_px (-4217071679/10000000000) (-207420667/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1533775159/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1470296089/10000000000) := imul_px (-1533775159/10000000000) (-1470296089/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-885139829/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-152696961/1000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (733881969/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (847503217/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp191 rp192 h1 h2
  have hx6r : (101827482395646513551/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (101827482395646513551/4096000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6302641/1048576) (6315087/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6161/1024) (6223/1048576) (by norm_num) hx6
  have hc6r : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9662399193/10000000000) := cos_encl2 _ (6161/1024) (isub (2407740197/2500000000) (9662399193/10000000000) (imul_nn (1205824381/1250000000) (9646764933/10000000000) pt236.1 hd6.1 (by norm_num)) (imul_nx (-781713/500000000) (781713/500000000) pt236.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1288538397/5000000000) := sin_encl2 _ (6161/1024) (iadd (-672906199/2500000000) (-1288538397/5000000000) (imul_py (-329296749/1250000000) (-1317163799/5000000000) pt236.2 hd6.1 (by norm_num)) (imul_px (-14312701/2500000000) (14312701/2500000000) pt236.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9662399193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1288538397/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (969291743/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (246541203/625000000) := imul_nn (969291743/2500000000) (246541203/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-1098851583/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1037462123/10000000000) := imul_px (-1098851583/10000000000) (-1037462123/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (1053443657/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1208844819/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (73782471/2000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (657544311/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp194 rp195 h1 h2
  have hx7r : (110588019680909412949/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (110588019680909412949/4096000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (61145/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (3835/2048) (215/32768) (by norm_num) hx7
  have hc7r : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1454660523/5000000000) := cos_encl2 _ (3835/2048) (isub (-3034681077/10000000000) (-1454660523/5000000000) (imul_py (-2972033049/10000000000) (-1485984537/5000000000) pt237.1 hd7.1 (by norm_num)) (imul_px (-15662007/2500000000) (15662007/2500000000) pt237.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (597977659/625000000) := sin_encl2 _ (3835/2048) (iadd (9528436339/10000000000) (597977659/625000000) (imul_nn (4773968339/5000000000) (1909628441/2000000000) pt237.2 hd7.1 (by norm_num)) (imul_nx (-19500339/10000000000) (19500339/10000000000) pt237.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1454660523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (597977659/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-286750517/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-541514577/5000000000) := imul_px (-286750517/2500000000) (-541514577/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (1773536537/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3616230339/10000000000) := imul_nn (1773536537/5000000000) (3616230339/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (479942623/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (333665121/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3915985429/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (85475493/200000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp197 rp198 h1 h2
  have hx8r : (118176742255153622731/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (118176742255153622731/4096000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3899653/1048576) (3914491/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7631/2048) (7419/1048576) (by norm_num) hx8
  have hc8r : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300734551/10000000000) := cos_encl2 _ (7631/2048) (isub (-2094755441/2500000000) (-8300734551/10000000000) (imul_py (-8339982533/10000000000) (-4169886891/5000000000) pt238.1 hd8.1 (by norm_num)) (imul_nx (-39039231/10000000000) (39039231/10000000000) pt238.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5458524759/10000000000) := sin_encl2 _ (7631/2048) (iadd (-1394169697/2500000000) (-5458524759/10000000000) (imul_py (-1379417707/2500000000) (-5517532719/10000000000) pt238.2 hd8.1 (by norm_num)) (imul_nx (-1475199/250000000) (1475199/250000000) pt238.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300734551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5458524759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2962432753/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-28874597/100000000) := imul_px (-2962432753/10000000000) (-28874597/100000000) hp8 hc8 (by norm_num)
  have hi8 : (-1971654491/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-949390091/5000000000) := imul_px (-1971654491/10000000000) (-949390091/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2002547507/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-97049951/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (972165469/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (593748617/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp200 rp201 h1 h2
  have hx9r : (31217617488635381251/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (31217617488635381251/1024000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1403257/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5489/1024) (1927/262144) (by norm_num) hx9
  have hc9r : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (380890123/625000000) := cos_encl2 _ (5489/1024) (isub (597685887/1000000000) (380890123/625000000) (imul_nn (6035468883/10000000000) (1207126391/2000000000) pt239.1 hd9.1 (by norm_num)) (imul_nx (-58610013/10000000000) (58610013/10000000000) pt239.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7928568753/10000000000) := sin_encl2 _ (5489/1024) (iadd (-8017519089/10000000000) (-7928568753/10000000000) (imul_py (-7973151631/10000000000) (-7972936211/10000000000) pt239.2 hd9.1 (by norm_num)) (imul_px (-22183729/5000000000) (22183729/5000000000) pt239.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (380890123/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7928568753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (979189039/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1015707479/5000000000) := imul_nn (979189039/5000000000) (1015707479/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1336253819/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2597875501/10000000000) := imul_px (-1336253819/5000000000) (-2597875501/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-44169429/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (239307871/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-7281767/100000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-222881033/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp203 rp204 h1 h2
  have hx10r : (13085821341989143441/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (13085821341989143441/409600000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (34857/65536) (35863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1105/2048) (503/65536) (by norm_num) hx10
  have hc10r : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (269338337/312500000) := cos_encl2 _ (1105/2048) (isub (2134927901/2500000000) (269338337/312500000) (imul_nn (2144785711/2500000000) (1072424443/1250000000) pt240.1 hd10.1 (by norm_num)) (imul_px (-985781/250000000) (985781/250000000) pt240.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601677369/5000000000) := sin_encl2 _ (1105/2048) (iadd (126787669/250000000) (2601677369/5000000000) (imul_nn (321084693/625000000) (513750641/1000000000) pt240.2 hd10.1 (by norm_num)) (imul_px (-8231041/1250000000) (8231041/1250000000) pt240.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (269338337/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2601677369/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (530469549/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1362756803/5000000000) := imul_nn (530469549/2000000000) (1362756803/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1575158523/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1645446009/10000000000) := imul_nn (1575158523/10000000000) (1645446009/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (652044579/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (801032337/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (846981823/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (88910311/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp206 rp207 h1 h2
  have hx11r : (68137393124175485827/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (68137393124175485827/2048000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1944355/1048576) (1961181/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1907/1024) (8413/1048576) (by norm_num) hx11
  have hc11r : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2797032539/10000000000) := cos_encl2 _ (1907/1024) (isub (-2950820491/10000000000) (-2797032539/10000000000) (imul_py (-2873972767/10000000000) (-2873880263/10000000000) pt241.1 hd11.1 (by norm_num)) (imul_px (-19211931/2500000000) (19211931/2500000000) pt241.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9601173303/10000000000) := sin_encl2 _ (1907/1024) (iadd (9554747743/10000000000) (9601173303/10000000000) (imul_nn (478890319/500000000) (4789057333/5000000000) pt241.2 hd11.1 (by norm_num)) (imul_nx (-23058637/10000000000) (23058637/10000000000) pt241.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2797032539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9601173303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-444853107/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-165536981/2000000000) := imul_px (-444853107/5000000000) (-165536981/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (2827396667/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2894863843/10000000000) := imul_nn (2827396667/10000000000) (2894863843/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (859236051/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2376444443/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (367437849/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4317428819/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp209 rp210 h1 h2
  have hx12r : (141219729814048577353/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (141219729814048577353/4096000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (802565/262144) (806907/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (6287/2048) (2171/262144) (by norm_num) hx12
  have hc12r : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9967976907/10000000000) := cos_encl2 _ (6287/2048) (isub (-9980196063/10000000000) (-9967976907/10000000000) (imul_py (-9974257511/10000000000) (-9973915459/10000000000) pt242.1 hd12.1 (by norm_num)) (imul_px (-742319/1250000000) (742319/1250000000) pt242.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (99959037/1250000000) := sin_encl2 _ (6287/2048) (iadd (158609983/2500000000) (99959037/1250000000) (imul_nn (358521909/5000000000) (71706841/1000000000) pt242.2 hd12.1 (by norm_num)) (imul_nx (-41301943/5000000000) (41301943/5000000000) pt242.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9967976907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (99959037/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-115241447/400000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2822182107/10000000000) := imul_px (-115241447/400000000) (-2822182107/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (179625719/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (230845647/10000000000) := imul_nn (179625719/10000000000) (230845647/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1162564073/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-6964651/156250000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3854004209/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2274137233/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp212 rp213 h1 h2
  have hx13r : (145768636933843301769/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (145768636933843301769/4096000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1093695/262144) (1098177/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4281/1024) (2241/262144) (by norm_num) hx13
  have hc13r : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-15613559/31250000) := cos_encl2 _ (4281/1024) (isub (-5143893047/10000000000) (-15613559/31250000) (imul_py (-2535104299/5000000000) (-5070023329/10000000000) pt243.1 hd13.1 (by norm_num)) (imul_nx (-73684449/10000000000) (73684449/10000000000) pt243.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1715135801/2000000000) := sin_encl2 _ (4281/1024) (iadd (-8662681717/10000000000) (-1715135801/2000000000) (imul_py (-8619337839/10000000000) (-8619022883/10000000000) pt243.2 hd13.1 (by norm_num)) (imul_nx (-21671939/5000000000) (21671939/5000000000) pt243.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-15613559/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1715135801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1426660007/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-42445077/312500000) := imul_px (-1426660007/10000000000) (-42445077/312500000) hp13 hc13 (by norm_num)
  have hi13 : (-1201298457/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2331277293/10000000000) := imul_px (-1201298457/5000000000) (-2331277293/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-32365301/125000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-56374379/312500000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (290281459/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2216997173/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp215 rp216 h1 h2
  have hx14r : (1874753338741392749/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (1874753338741392749/51200000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2726411/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2667/512) (4597/524288) (by norm_num) hx14
  have hc14r : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2420719631/5000000000) := cos_encl2 _ (2667/512) (isub (4687076467/10000000000) (2420719631/5000000000) (imul_nn (2382083147/5000000000) (952869887/2000000000) pt244.1 hd14.1 (by norm_num)) (imul_nx (-77089827/10000000000) (77089827/10000000000) pt244.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749985103/10000000000) := sin_encl2 _ (2667/512) (iadd (-8833871479/10000000000) (-8749985103/10000000000) (imul_py (-4396048637/5000000000) (-2197939827/2500000000) pt244.2 hd14.1 (by norm_num)) (imul_px (-8354841/2000000000) (8354841/2000000000) pt244.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2420719631/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749985103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1227110381/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1293929767/10000000000) := imul_nn (1227110381/10000000000) (1293929767/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-472190547/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-286351141/1250000000) := imul_px (-472190547/2000000000) (-286351141/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-1362113699/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-510050361/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-5684659/62500000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-14762391/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp218 rp219 h1 h2
  have hx15r : (153901200978786332201/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (153901200978786332201/4096000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3228325/524288) (3237723/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12629/2048) (4699/524288) (by norm_num) hx15
  have hc15r : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9942438461/10000000000) := cos_encl2 _ (12629/2048) (isub (396846861/400000000) (9942438461/10000000000) (imul_nn (310362673/312500000) (198640089/200000000) pt245.1 hd15.1 (by norm_num)) (imul_nx (-10434011/10000000000) (10434011/10000000000) pt245.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-21502091/200000000) := sin_encl2 _ (12629/2048) (iadd (-626592549/5000000000) (-21502091/200000000) (imul_py (-291042051/2500000000) (-291030361/2500000000) pt245.2 hd15.1 (by norm_num)) (imul_px (-44508447/5000000000) (44508447/5000000000) pt245.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9942438461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-21502091/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2508007583/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (641782007/2500000000) := imul_nn (2508007583/10000000000) (641782007/2500000000) hp15 hc15 (by norm_num)
  have hi15 : (-64714237/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-33972429/1250000000) := imul_px (-64714237/2000000000) (-33972429/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (286473471/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2057077667/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-9864933/80000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-345591387/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp221 rp222 h1 h2
  have hx16r : (78784494836777814851/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19705481196145044501/512000000000000000) := imul_nn (78784494836777814851/2048000000000000000) (19705481196145044501/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (403415/524288) (413225/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1595/2048) (4905/524288) (by norm_num) hx16
  have hc16r : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (448951599/625000000) := cos_encl2 _ (1595/2048) (isub (3525740713/5000000000) (448951599/625000000) (imul_nn (3558598881/5000000000) (55605541/78125000) pt246.1 hd16.1 (by norm_num)) (imul_px (-4107271/625000000) (4107271/625000000) pt246.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3545453757/5000000000) := sin_encl2 _ (1595/2048) (iadd (1739355937/2500000000) (3545453757/5000000000) (imul_nn (7024011927/10000000000) (1404863867/2000000000) pt246.2 hd16.1 (by norm_num)) (imul_px (-66588179/10000000000) (66588179/10000000000) pt246.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (448951599/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3545453757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1725094539/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1795807253/10000000000) := imul_nn (1725094539/10000000000) (1795807253/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (425521/2500000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (443181931/2500000000) := imul_nn (425521/2500000) (443181931/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2870988423/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (96322123/250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (3751739/80000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1427136337/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp224 rp225 h1 h2
  have hx17r : (40253586889001347589/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80545422158199608619/2048000000000000000) := imul_nn (40253586889001347589/1024000000000000000) (80545422158199608619/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (422321/262144) (427343/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (3319/2048) (2511/262144) (by norm_num) hx17
  have hc17r : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80438879/2000000000) := cos_encl2 _ (3319/2048) (isub (-593553741/10000000000) (-80438879/2000000000) (imul_py (-497885489/10000000000) (-497862647/10000000000) pt247.1 hd17.1 (by norm_num)) (imul_px (-23917063/2500000000) (23917063/2500000000) pt247.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992366911/10000000000) := sin_encl2 _ (3319/2048) (iadd (9982370523/10000000000) (9992366911/10000000000) (imul_nn (4993569811/5000000000) (2496899453/2500000000) pt247.2 hd17.1 (by norm_num)) (imul_nx (-4769099/10000000000) (4769099/10000000000) pt247.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-80438879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9992366911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-71979007/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-19082199/2000000000) := imul_px (-71979007/5000000000) (-19082199/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (1184039259/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2423506403/10000000000) := imul_nn (1184039259/5000000000) (2423506403/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2727030409/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (150298957/400000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2837045893/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (192532137/500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp227 rp228 h1 h2
  have hx18r : (20532839671617934393/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4108518935262775937/102400000000000000) := imul_nn (20532839671617934393/512000000000000000) (4108518935262775937/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2520773/1048576) (2540859/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4943/2048) (10043/1048576) (by norm_num) hx18
  have hc18r : (-1505734681/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1480174377/2000000000) := cos_encl2 _ (4943/2048) (isub (-1505734681/2000000000) (-1480174377/2000000000) (imul_py (-3732471921/5000000000) (-933075181/1250000000) pt248.1 hd18.1 (by norm_num)) (imul_px (-63729563/10000000000) (63729563/10000000000) pt248.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3291057291/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3362707263/5000000000) := sin_encl2 _ (4943/2048) (iadd (3291057291/5000000000) (3362707263/5000000000) (imul_nn (6653611957/10000000000) (6653917151/10000000000) pt248.2 hd18.1 (by norm_num)) (imul_nx (-571979/80000000) (571979/80000000) pt248.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1505734681/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1480174377/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3291057291/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3362707263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1774526357/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-213181527/1250000000) := imul_px (-1774526357/10000000000) (-213181527/1250000000) hp18 hc18 (by norm_num)
  have hi18 : (23699661/156250000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (317039263/2000000000) := imul_nn (23699661/156250000) (317039263/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (238126013/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2052021709/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4353824197/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1087167811/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp230 rp231 h1 h2
  have hx19r : (167335411624954473669/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10463431967343524393/256000000000000000) := imul_nn (167335411624954473669/4096000000000000000) (10463431967343524393/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3307477/1048576) (3328043/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (405/128) (10283/1048576) (by norm_num) hx19
  have hc19r : (-9999678987/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9994791557/10000000000) := cos_encl2 _ (405/128) (isub (-9999678987/10000000000) (-9994791557/10000000000) (imul_py (-9997475637/10000000000) (-9996994907/10000000000) pt249.1 hd19.1 (by norm_num)) (imul_nx (-44067/200000000) (44067/200000000) pt249.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-80680283/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-126627177/10000000000) := sin_encl2 _ (405/128) (iadd (-80680283/2500000000) (-126627177/10000000000) (imul_py (-224679557/10000000000) (-14041797/625000000) pt249.2 hd19.1 (by norm_num)) (imul_nx (-3921663/400000000) (3921663/400000000) pt249.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9999678987/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9994791557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-80680283/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-126627177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2294085291/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-28010211/125000000) := imul_px (-2294085291/10000000000) (-28010211/125000000) hp19 hc19 (by norm_num)
  have hi19 : (-74037357/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-14194809/5000000000) := imul_px (-74037357/10000000000) (-14194809/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1341581239/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-188795171/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (106994671/250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5407449437/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp251 rp252 h1 h2
  have hx20r : (170250460838293327719/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85165672804891882523/2048000000000000000) := imul_nn (170250460838293327719/4096000000000000000) (85165672804891882523/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4053729/1048576) (4074783/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (3969/1024) (10527/1048576) (by norm_num) hx20
  have hc20r : (-7489714113/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7354786947/10000000000) := cos_encl2 _ (3969/1024) (isub (-7489714113/10000000000) (-7354786947/10000000000) (imul_py (-3711218777/5000000000) (-3711031753/5000000000) pt250.1 hd20.1 (by norm_num)) (imul_nx (-67276559/10000000000) (67276559/10000000000) pt250.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1693954057/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6626445927/10000000000) := sin_encl2 _ (3969/1024) (iadd (-1693954057/2500000000) (-6626445927/10000000000) (imul_py (-6701299931/10000000000) (-418810139/625000000) pt250.2 hd20.1 (by norm_num)) (imul_nx (-74516297/10000000000) (74516297/10000000000) pt250.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-7489714113/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7354786947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1693954057/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6626445927/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-334950417/2000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1606536233/10000000000) := imul_px (-334950417/2000000000) (-1606536233/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1515119561/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1447441721/10000000000) := imul_px (-1515119561/10000000000) (-1447441721/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-754083331/2500000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-448832851/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2764667279/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (990001929/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp254 rp255 h1 h2
  have hx21r : (173023254658206317711/4096000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (540954552387904333/12800000000000000) := imul_nn (173023254658206317711/4096000000000000000) (540954552387904333/12800000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (2381577/524288) (2392311/524288) hx21r (by norm_num)
  have hd21 := dtrig _ (2331/512) (5367/524288) (by norm_num) hx21
  have hc21r : (-1690837661/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-59544933/400000000) := cos_encl2 _ (2331/512) (isub (-1690837661/10000000000) (-59544933/400000000) (imul_py (-794886071/5000000000) (-397422211/2500000000) pt253.1 hd21.1 (by norm_num)) (imul_nx (-101065519/10000000000) (101065519/10000000000) pt253.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9889096607/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1971206229/2000000000) := sin_encl2 _ (2331/512) (iadd (-9889096607/10000000000) (-1971206229/2000000000) (imul_py (-4936411261/5000000000) (-987230523/1000000000) pt253.2 hd21.1 (by norm_num)) (imul_nx (-3254817/2000000000) (3254817/2000000000) pt253.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-1690837661/10000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-59544933/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9889096607/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1971206229/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-368971261/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-158604309/5000000000) := imul_px (-368971261/10000000000) (-158604309/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1078989583/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1050103801/5000000000) := imul_px (-1078989583/5000000000) (-1050103801/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-677060917/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1056270011/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (606688113/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (929900057/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (32492681/312500000) (1692652293/10000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (168352989/200000000) (12908265977/5000000000) hT hI21 (by norm_num)
  have e3 := icmul (-7748396481/10000000000) (-3330690489/5000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (1709018761/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (20847803269/10000000000) := iadd (1709018761/10000000000) (20847803269/10000000000) (iadd (4728707621/5000000000) (27509184247/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-46992589867/10000000000) (-3663872131/1250000000) hT hS21 (by norm_num)
  have f2 := imul_py (-929900057/10000000000) (-59720861/2000000000) hM hI21 (by norm_num)
  have f3 := icmul (-22658781243/5000000000) (-22052179821/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (-8092581/31250000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (3387297099/2000000000) := isub (-8092581/31250000) (3387297099/2000000000) (isub (-23346992781/5000000000) (-28381076991/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (39031529/2500000000) (184485631/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-29955659039/10000000000) (-29139867731/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-29799532923/10000000000) (-289553821/100000000) u1 u2 (by norm_num)
  have v1 := imul_px (-102436367/200000000) (-4401192131/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (1033695929/10000000000) (1078989583/10000000000) hM hi21 (by norm_num)
  have hYI := isub (-6200807933/10000000000) (-271744403/500000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1929457190037/10000000000) (-60235919971/312500000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (542240143/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (61143529369/10000000000) (35595712623/5000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-468057173/10000000000) (0) hwi hi21 (by norm_num)
  have hZ := iadd (15168868049/2500000000) (35595712623/5000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-20007103/2500000000) (0) hwi hr21 (by norm_num)
  have g4 := imul_nx (101206349629/2500000000) (416372841779/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-416452870191/10000000000) (-101206349629/2500000000) g3 g4 (by norm_num)
  have hPR2 : (8213742747/5000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (36030075387/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-304954529/2000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (4607609867/2500000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8213742747/5000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 21 σ t (1/2) (65/128) (28429/2048) (3661091/16777216) (8213742747/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

end RB2_H_c26
end EM

#print axioms EM.RB2_H_c26.tile0
#print axioms EM.RB2_H_c26.tile1
#print axioms EM.RB2_H_c26.tile2
#print axioms EM.RB2_H_c26.tile3
#print axioms EM.RB2_H_c26.tile4
#print axioms EM.RB2_H_c26.tile5
#print axioms EM.RB2_H_c26.tile6
#print axioms EM.RB2_H_c26.tile7
#print axioms EM.RB2_H_c26.tile8
#print axioms EM.RB2_H_c26.tile9
