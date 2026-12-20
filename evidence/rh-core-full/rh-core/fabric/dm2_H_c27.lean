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
namespace RB2_H_c27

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

theorem pt0 : ((-4910068087/5000000000) ≤ Real.cos (6823/2048) ∧ Real.cos (6823/2048) ≤ (-9820136173/10000000000)) ∧ ((-1888101041/10000000000) ≤ Real.sin (6823/2048) ∧ Real.sin (6823/2048) ≤ (-23601263/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (33/64) 66 128 (5867745/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (11799217/16777216) :=
  rpow_hi 2 (by norm_num) (65/128) 65 128 (11799217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-4460688621/5000000000) ≤ Real.cos (2737/1024) ∧ Real.cos (2737/1024) ≤ (-8921377241/10000000000)) ∧ ((903527047/2000000000) ≤ Real.sin (2737/1024) ∧ Real.sin (2737/1024) ≤ (1129408809/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (33/64) 66 128 (9521473/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (300111/524288) :=
  rpow_hi 3 (by norm_num) (65/128) 65 128 (300111/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((9285269253/10000000000) ≤ Real.cos (779/2048) ∧ Real.cos (779/2048) ≤ (4642634627/5000000000)) ∧ ((742530131/2000000000) ≤ Real.sin (779/2048) ∧ Real.sin (779/2048) ≤ (116020333/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (33/64) 66 128 (8208855/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (8298249/16777216) :=
  rpow_hi 4 (by norm_num) (65/128) 65 128 (8298249/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9447408083/10000000000) ≤ Real.cos (3559/1024) ∧ Real.cos (3559/1024) ≤ (-4723704041/5000000000)) ∧ ((-409772813/1250000000) ≤ Real.sin (3559/1024) ∧ Real.sin (3559/1024) ≤ (-3278182503/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (33/64) 66 128 (1829167/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1852313/4194304) :=
  rpow_hi 5 (by norm_num) (65/128) 65 128 (1852313/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((4807615843/5000000000) ≤ Real.cos (6149/1024) ∧ Real.cos (6149/1024) ≤ (9615231687/10000000000)) ∧ ((-549447709/2000000000) ≤ Real.sin (6149/1024) ∧ Real.sin (6149/1024) ≤ (-171702409/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (33/64) 66 128 (6660173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (6754063/16777216) :=
  rpow_hi 6 (by norm_num) (65/128) 65 128 (6754063/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-712645039/2500000000) ≤ Real.cos (3809/2048) ∧ Real.cos (3809/2048) ≤ (-570116031/2000000000)) ∧ ((1198137831/1250000000) ≤ Real.sin (3809/2048) ∧ Real.sin (3809/2048) ≤ (9585102649/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (33/64) 66 128 (768911/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3122761/8388608) :=
  rpow_hi 7 (by norm_num) (65/128) 65 128 (3122761/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-2104318723/2500000000) ≤ Real.cos (3801/1024) ∧ Real.cos (3801/1024) ≤ (-8417274891/10000000000)) ∧ ((-2699513077/5000000000) ≤ Real.sin (3801/1024) ∧ Real.sin (3801/1024) ≤ (-5399026153/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (33/64) 66 128 (2871005/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5836059/16777216) :=
  rpow_hi 8 (by norm_num) (65/128) 65 128 (5836059/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((5922129561/10000000000) ≤ Real.cos (10949/2048) ∧ Real.cos (10949/2048) ≤ (2961064781/5000000000)) ∧ ((-8057814931/10000000000) ≤ Real.sin (10949/2048) ∧ Real.sin (10949/2048) ≤ (-805781493/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (33/64) 66 128 (5403665/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (5497229/16777216) :=
  rpow_hi 9 (by norm_num) (65/128) 65 128 (5497229/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((346246989/400000000) ≤ Real.cos (537/1024) ∧ Real.cos (537/1024) ≤ (4328087363/5000000000)) ∧ ((5007058929/10000000000) ≤ Real.sin (537/1024) ∧ Real.sin (537/1024) ≤ (500705893/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (33/64) 66 128 (2558967/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2605419/8388608) :=
  rpow_hi 10 (by norm_num) (65/128) 65 128 (2605419/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-1359635751/5000000000) ≤ Real.cos (3781/2048) ∧ Real.cos (3781/2048) ≤ (-2719271501/10000000000)) ∧ ((9623178399/10000000000) ≤ Real.sin (3781/2048) ∧ Real.sin (3781/2048) ≤ (12028973/12500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (33/64) 66 128 (4872497/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4964641/16777216) :=
  rpow_hi 11 (by norm_num) (65/128) 65 128 (4964641/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-4980489561/5000000000) ≤ Real.cos (6253/2048) ∧ Real.cos (6253/2048) ≤ (-9960979121/10000000000)) ∧ ((882550249/10000000000) ≤ Real.sin (6253/2048) ∧ Real.sin (6253/2048) ≤ (3530201/40000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (33/64) 66 128 (2329361/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1187513/4194304) :=
  rpow_hi 12 (by norm_num) (65/128) 65 128 (1187513/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-5216764173/10000000000) ≤ Real.cos (8527/2048) ∧ Real.cos (8527/2048) ≤ (-1304191043/2500000000)) ∧ ((-8531434321/10000000000) ≤ Real.sin (8527/2048) ∧ Real.sin (8527/2048) ≤ (-106642929/125000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (33/64) 66 128 (4470361/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (2280425/8388608) :=
  rpow_hi 13 (by norm_num) (65/128) 65 128 (2280425/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((1153351363/2500000000) ≤ Real.cos (10633/2048) ∧ Real.cos (10633/2048) ≤ (4613405453/10000000000)) ∧ ((-8872231407/10000000000) ≤ Real.sin (10633/2048) ∧ Real.sin (10633/2048) ≤ (-4436115703/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (33/64) 66 128 (4302763/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4392401/16777216) :=
  rpow_hi 14 (by norm_num) (65/128) 65 128 (4392401/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9910007201/10000000000) ≤ Real.cos (12593/2048) ∧ Real.cos (12593/2048) ≤ (4955003601/5000000000)) ∧ ((-10708523/80000000) ≤ Real.sin (12593/2048) ∧ Real.sin (12593/2048) ≤ (-669282687/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (33/64) 66 128 (4152385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (530147/2097152) :=
  rpow_hi 15 (by norm_num) (65/128) 65 128 (530147/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((3621622511/5000000000) ≤ Real.cos (779/1024) ∧ Real.cos (779/1024) ≤ (7243245023/10000000000)) ∧ ((1378918439/2000000000) ≤ Real.sin (779/1024) ∧ Real.sin (779/1024) ≤ (1723648049/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (33/64) 66 128 (4016477/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (4104431/16777216) :=
  rpow_hi 16 (by norm_num) (65/128) 65 128 (4104431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-153806599/5000000000) ≤ Real.cos (205/128) ∧ Real.cos (205/128) ≤ (-307613197/10000000000)) ∧ ((4997633793/5000000000) ≤ Real.sin (205/128) ∧ Real.sin (205/128) ≤ (9995267587/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (33/64) 66 128 (3892865/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1989999/8388608) :=
  rpow_hi 17 (by norm_num) (65/128) 65 128 (1989999/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-7336887681/10000000000) ≤ Real.cos (613/256) ∧ Real.cos (613/256) ≤ (-11463887/15625000)) ∧ ((6794856817/10000000000) ≤ Real.sin (613/256) ∧ Real.sin (613/256) ≤ (3397428409/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (33/64) 66 128 (118119/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (483267/2097152) :=
  rpow_hi 18 (by norm_num) (65/128) 65 128 (483267/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-1249994603/1250000000) ≤ Real.cos (805/256) ∧ Real.cos (805/256) ≤ (-9999956823/10000000000)) ∧ ((-14692961/5000000000) ≤ Real.sin (805/256) ∧ Real.sin (805/256) ≤ (-29385921/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (33/64) 66 128 (229743/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3761431/16777216) :=
  rpow_hi 19 (by norm_num) (65/128) 65 128 (3761431/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-4905399951/5000000000) ≤ Real.cos (6833/2048) ∧ Real.cos (6833/2048) ≤ (-9810799901/10000000000)) ∧ ((-968014113/5000000000) ≤ Real.sin (6833/2048) ∧ Real.sin (6833/2048) ≤ (-77441129/400000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt55 : ((-4477112903/5000000000) ≤ Real.cos (5489/2048) ∧ Real.cos (5489/2048) ≤ (-1790845161/2000000000)) ∧ ((4452172529/10000000000) ≤ Real.sin (5489/2048) ∧ Real.sin (5489/2048) ≤ (445217253/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt56 : ((4625213313/5000000000) ≤ Real.cos (399/1024) ∧ Real.cos (399/1024) ≤ (9250426627/10000000000)) ∧ ((1899316141/5000000000) ≤ Real.sin (399/1024) ∧ Real.sin (399/1024) ≤ (3798632283/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt57 : ((-1176456103/1250000000) ≤ Real.cos (1785/512) ∧ Real.cos (1785/512) ≤ (-9411648823/10000000000)) ∧ ((-3379477241/10000000000) ≤ Real.sin (1785/512) ∧ Real.sin (1785/512) ≤ (-84486931/250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt58 : ((2411691233/2500000000) ≤ Real.cos (6161/1024) ∧ Real.cos (6161/1024) ≤ (9646764933/10000000000)) ∧ ((-329296749/1250000000) ≤ Real.sin (6161/1024) ∧ Real.sin (6161/1024) ≤ (-2634373991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt59 : ((-2972033049/10000000000) ≤ Real.cos (3835/2048) ∧ Real.cos (3835/2048) ≤ (-371504131/1250000000)) ∧ ((2387035551/2500000000) ≤ Real.sin (3835/2048) ∧ Real.sin (3835/2048) ≤ (1909628441/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt60 : ((-8339982533/10000000000) ≤ Real.cos (7631/2048) ∧ Real.cos (7631/2048) ≤ (-2084995633/2500000000)) ∧ ((-1379417707/2500000000) ≤ Real.sin (7631/2048) ∧ Real.sin (7631/2048) ≤ (-5517670827/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((3017815977/5000000000) ≤ Real.cos (5489/1024) ∧ Real.cos (5489/1024) ≤ (1207126391/2000000000)) ∧ ((-7973151631/10000000000) ≤ Real.sin (5489/1024) ∧ Real.sin (5489/1024) ≤ (-797315163/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((8579395543/10000000000) ≤ Real.cos (1105/2048) ∧ Real.cos (1105/2048) ≤ (1072424443/1250000000)) ∧ ((5137506409/10000000000) ≤ Real.sin (1105/2048) ∧ Real.sin (1105/2048) ≤ (513750641/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-2873972767/10000000000) ≤ Real.cos (1907/1024) ∧ Real.cos (1907/1024) ≤ (-1436986383/5000000000)) ∧ ((1915622933/2000000000) ≤ Real.sin (1907/1024) ∧ Real.sin (1907/1024) ≤ (4789057333/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((-9974257511/10000000000) ≤ Real.cos (6287/2048) ∧ Real.cos (6287/2048) ≤ (-997425751/1000000000)) ∧ ((717068409/10000000000) ≤ Real.sin (6287/2048) ∧ Real.sin (6287/2048) ≤ (71706841/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-2535104299/5000000000) ≤ Real.cos (4281/1024) ∧ Real.cos (4281/1024) ≤ (-5070208597/10000000000)) ∧ ((-8619337839/10000000000) ≤ Real.sin (4281/1024) ∧ Real.sin (4281/1024) ≤ (-4309668919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((2382174717/5000000000) ≤ Real.cos (2667/512) ∧ Real.cos (2667/512) ≤ (952869887/2000000000)) ∧ ((-4396048637/5000000000) ≤ Real.sin (2667/512) ∧ Real.sin (2667/512) ≤ (-8792097273/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((9932004449/10000000000) ≤ Real.cos (12629/2048) ∧ Real.cos (12629/2048) ≤ (198640089/200000000)) ∧ ((-291042051/2500000000) ≤ Real.sin (12629/2048) ∧ Real.sin (12629/2048) ≤ (-1164168203/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((7117509247/10000000000) ≤ Real.cos (1595/2048) ∧ Real.cos (1595/2048) ≤ (55605541/78125000)) ∧ ((3512159667/5000000000) ≤ Real.sin (1595/2048) ∧ Real.sin (1595/2048) ≤ (1404863867/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-497885489/10000000000) ≤ Real.cos (3319/2048) ∧ Real.cos (3319/2048) ≤ (-31117843/625000000)) ∧ ((9987597811/10000000000) ≤ Real.sin (3319/2048) ∧ Real.sin (3319/2048) ≤ (2496899453/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-3732471921/5000000000) ≤ Real.cos (4943/2048) ∧ Real.cos (4943/2048) ≤ (-7464943841/10000000000)) ∧ ((133078343/200000000) ≤ Real.sin (4943/2048) ∧ Real.sin (4943/2048) ≤ (6653917151/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-9997475637/10000000000) ≤ Real.cos (405/128) ∧ Real.cos (405/128) ≤ (-2499368909/2500000000)) ∧ ((-224679557/10000000000) ≤ Real.sin (405/128) ∧ Real.sin (405/128) ≤ (-56169889/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((-3711218777/5000000000) ≤ Real.cos (3969/1024) ∧ Real.cos (3969/1024) ≤ (-7422437553/10000000000)) ∧ ((-6701299931/10000000000) ≤ Real.sin (3969/1024) ∧ Real.sin (3969/1024) ≤ (-670129993/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp73 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (33/64) 66 128 (1789971/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp74 : (((20:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (3664721/16777216) :=
  rpow_hi 20 (by norm_num) (65/128) 65 128 (3664721/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt75 : ((-9802197261/10000000000) ≤ Real.cos (3421/1024) ∧ Real.cos (3421/1024) ≤ (-490109863/500000000)) ∧ ((-98956163/500000000) ≤ Real.sin (3421/1024) ∧ Real.sin (3421/1024) ≤ (-1979123259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp76 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (65/128) 65 128 (2949803/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp77 : (((2:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5931643/8388608) :=
  rpow_hi 2 (by norm_num) (1/2) 64 128 (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt78 : ((-898659403/1000000000) ≤ Real.cos (43/16) ∧ Real.cos (43/16) ≤ (-8986594029/10000000000)) ∧ ((438647099/1000000000) ≤ Real.sin (43/16) ∧ Real.sin (43/16) ≤ (4386470991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp79 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (65/128) 65 128 (9603547/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp80 : (((3:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (9686333/16777216) :=
  rpow_hi 3 (by norm_num) (1/2) 64 128 (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt81 : ((1843336671/2000000000) ≤ Real.cos (51/128) ∧ Real.cos (51/128) ≤ (2304170839/2500000000)) ∧ ((3879787097/10000000000) ≤ Real.sin (51/128) ∧ Real.sin (51/128) ≤ (1939893549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp82 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (65/128) 65 128 (2074561/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((4:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4194305/8388608) :=
  rpow_hi 4 (by norm_num) (1/2) 64 128 (4194305/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt84 : ((-9374803523/10000000000) ≤ Real.cos (3581/1024) ∧ Real.cos (3581/1024) ≤ (-4687401761/5000000000)) ∧ ((-435047751/1250000000) ≤ Real.sin (3581/1024) ∧ Real.sin (3581/1024) ≤ (-3480382007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp85 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (65/128) 65 128 (7409247/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (((5:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3751501/8388608) :=
  rpow_hi 5 (by norm_num) (1/2) 64 128 (3751501/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt87 : ((9676973413/10000000000) ≤ Real.cos (6173/1024) ∧ Real.cos (6173/1024) ≤ (4838486707/5000000000)) ∧ ((-2521147667/10000000000) ≤ Real.sin (6173/1024) ∧ Real.sin (6173/1024) ≤ (-1260573833/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp88 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (65/128) 65 128 (3377029/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((6:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (856159/2097152) :=
  rpow_hi 6 (by norm_num) (1/2) 64 128 (856159/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt90 : ((-1548824977/5000000000) ≤ Real.cos (1931/1024) ∧ Real.cos (1931/1024) ≤ (-3097649953/10000000000)) ∧ ((9508131507/10000000000) ≤ Real.sin (1931/1024) ∧ Real.sin (1931/1024) ≤ (2377032877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp91 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (65/128) 65 128 (6245517/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (((7:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3170597/8388608) :=
  rpow_hi 7 (by norm_num) (1/2) 64 128 (3170597/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt93 : ((-4131884267/5000000000) ≤ Real.cos (7659/2048) ∧ Real.cos (7659/2048) ≤ (-8263768533/10000000000)) ∧ ((-5631174801/10000000000) ≤ Real.sin (7659/2048) ∧ Real.sin (7659/2048) ≤ (-14077937/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp94 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (65/128) 65 128 (2918027/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((8:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1482911/4194304) :=
  rpow_hi 8 (by norm_num) (1/2) 64 128 (1482911/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt96 : ((6151774449/10000000000) ≤ Real.cos (43/8) ∧ Real.cos (43/8) ≤ (123035489/200000000)) ∧ ((-1970971701/2500000000) ≤ Real.sin (43/8) ∧ Real.sin (43/8) ≤ (-7883886803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp97 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (65/128) 65 128 (687153/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (((9:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (699051/2097152) :=
  rpow_hi 9 (by norm_num) (1/2) 64 128 (699051/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt99 : ((1700130137/2000000000) ≤ Real.cos (71/128) ∧ Real.cos (71/128) ≤ (4250325343/5000000000)) ∧ ((1053355361/2000000000) ≤ Real.sin (71/128) ∧ Real.sin (71/128) ≤ (2633388403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp100 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (65/128) 65 128 (5210833/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((10:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (331589/1048576) :=
  rpow_hi 10 (by norm_num) (1/2) 64 128 (331589/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt102 : ((-30232739/100000000) ≤ Real.cos (1923/1024) ∧ Real.cos (1923/1024) ≤ (-3023273899/10000000000)) ∧ ((595752593/625000000) ≤ Real.sin (1923/1024) ∧ Real.sin (1923/1024) ≤ (9532041489/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp103 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (65/128) 65 128 (1241159/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (((11:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (5058523/16777216) :=
  rpow_hi 11 (by norm_num) (1/2) 64 128 (5058523/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt105 : ((-9984516517/10000000000) ≤ Real.cos (395/128) ∧ Real.cos (395/128) ≤ (-2496129129/2500000000)) ∧ ((556264261/10000000000) ≤ Real.sin (395/128) ∧ Real.sin (395/128) ≤ (278132131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp106 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (65/128) 65 128 (4750047/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((12:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (151349/524288) :=
  rpow_hi 12 (by norm_num) (1/2) 64 128 (151349/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt108 : ((-2463211003/5000000000) ≤ Real.cos (2149/512) ∧ Real.cos (2149/512) ≤ (-985284401/2000000000)) ∧ ((-8702319589/10000000000) ≤ Real.sin (2149/512) ∧ Real.sin (2149/512) ≤ (-2175579897/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp109 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (65/128) 65 128 (4560845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (((13:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4653165/16777216) :=
  rpow_hi 13 (by norm_num) (1/2) 64 128 (4653165/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt111 : ((491815401/1000000000) ≤ Real.cos (669/128) ∧ Real.cos (669/128) ≤ (4918154011/10000000000)) ∧ ((-1741398991/2000000000) ≤ Real.sin (669/128) ∧ Real.sin (669/128) ≤ (-4353497477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp112 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (65/128) 65 128 (1098099/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((14:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2241951/8388608) :=
  rpow_hi 14 (by norm_num) (1/2) 64 128 (2241951/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt114 : ((9951414807/10000000000) ≤ Real.cos (6333/1024) ∧ Real.cos (6333/1024) ≤ (1243926851/1250000000)) ∧ ((-984552353/10000000000) ≤ Real.sin (6333/1024) ∧ Real.sin (6333/1024) ≤ (-30767261/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp115 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (65/128) 65 128 (4241171/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (((15:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4331861/16777216) :=
  rpow_hi 15 (by norm_num) (1/2) 64 128 (4331861/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt117 : ((1397191503/2000000000) ≤ Real.cos (1633/2048) ∧ Real.cos (1633/2048) ≤ (1746489379/2500000000)) ∧ ((7155165797/10000000000) ≤ Real.sin (1633/2048) ∧ Real.sin (1633/2048) ≤ (3577582899/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp118 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (65/128) 65 128 (2052213/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((16:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (2097153/8388608) :=
  rpow_hi 16 (by norm_num) (1/2) 64 128 (2097153/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-683105909/10000000000) ≤ Real.cos (3357/2048) ∧ Real.cos (3357/2048) ≤ (-170776477/2500000000)) ∧ ((9976641033/10000000000) ≤ Real.sin (3357/2048) ∧ Real.sin (3357/2048) ≤ (4988320517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (65/128) 65 128 (3979993/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((17:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (4069075/16777216) :=
  rpow_hi 17 (by norm_num) (1/2) 64 128 (4069075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-7590293037/10000000000) ≤ Real.cos (2491/1024) ∧ Real.cos (2491/1024) ≤ (-1897573259/2500000000)) ∧ ((1302112923/2000000000) ≤ Real.sin (2491/1024) ∧ Real.sin (2491/1024) ≤ (813820577/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (65/128) 65 128 (3866131/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((18:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1977215/8388608) :=
  rpow_hi 18 (by norm_num) (1/2) 64 128 (1977215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((-9991180837/10000000000) ≤ Real.cos (815/256) ∧ Real.cos (815/256) ≤ (-2497795209/2500000000)) ∧ ((-209943743/5000000000) ≤ Real.sin (815/256) ∧ Real.sin (815/256) ≤ (-83977497/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (65/128) 65 128 (1880713/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((19:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (15035/65536) :=
  rpow_hi 19 (by norm_num) (1/2) 64 128 (15035/65536) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-3645072719/5000000000) ≤ Real.cos (3989/1024) ∧ Real.cos (3989/1024) ≤ (-7290145437/10000000000)) ∧ ((-6844982067/10000000000) ≤ Real.sin (3989/1024) ∧ Real.sin (3989/1024) ≤ (-3422491033/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (65/128) 65 128 (916179/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((20:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1875751/8388608) :=
  rpow_hi 20 (by norm_num) (1/2) 64 128 (1875751/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((-1386982047/10000000000) ≤ Real.cos (4683/1024) ∧ Real.cos (4683/1024) ≤ (-693491023/5000000000)) ∧ ((-198066939/200000000) ≤ Real.sin (4683/1024) ∧ Real.sin (4683/1024) ≤ (-9903346949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (65/128) 65 128 (3575033/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((21:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3661091/16777216) :=
  rpow_hi 21 (by norm_num) (1/2) 64 128 (3661091/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-244810419/250000000) ≤ Real.cos (1713/512) ∧ Real.cos (1713/512) ≤ (-9792416759/10000000000)) ∧ ((-253370221/1250000000) ≤ Real.sin (1713/512) ∧ Real.sin (1713/512) ≤ (-2026961767/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt136 : ((-9018480177/10000000000) ≤ Real.cos (5519/2048) ∧ Real.cos (5519/2048) ≤ (-563655011/625000000)) ∧ ((864106829/2000000000) ≤ Real.sin (5519/2048) ∧ Real.sin (5519/2048) ≤ (2160267073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt137 : ((1793026/1953125) ≤ Real.cos (835/2048) ∧ Real.cos (835/2048) ≤ (9180293121/10000000000)) ∧ ((1982562623/5000000000) ≤ Real.sin (835/2048) ∧ Real.sin (835/2048) ≤ (3965125247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt138 : ((-2334655949/2500000000) ≤ Real.cos (7183/2048) ∧ Real.cos (7183/2048) ≤ (-1867724759/2000000000)) ∧ ((-3576325713/10000000000) ≤ Real.sin (7183/2048) ∧ Real.sin (7183/2048) ≤ (-223520357/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt139 : ((4852926489/5000000000) ≤ Real.cos (6185/1024) ∧ Real.cos (6185/1024) ≤ (9705852979/10000000000)) ∧ ((-2407575119/10000000000) ≤ Real.sin (6185/1024) ∧ Real.sin (6185/1024) ≤ (-1203787559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt140 : ((-321810579/1000000000) ≤ Real.cos (243/128) ∧ Real.cos (243/128) ≤ (-3218105789/10000000000)) ∧ ((4734020361/5000000000) ≤ Real.sin (243/128) ∧ Real.sin (243/128) ≤ (9468040723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt141 : ((-4093004947/5000000000) ≤ Real.cos (7687/2048) ∧ Real.cos (7687/2048) ≤ (-8186009893/10000000000)) ∧ ((-5743626209/10000000000) ≤ Real.sin (7687/2048) ∧ Real.sin (7687/2048) ≤ (-179488319/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt142 : ((313329847/500000000) ≤ Real.cos (5519/1024) ∧ Real.cos (5519/1024) ≤ (6266596941/10000000000)) ∧ ((-7792930309/10000000000) ≤ Real.sin (5519/1024) ∧ Real.sin (5519/1024) ≤ (-1948232577/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt143 : ((8419958193/10000000000) ≤ Real.cos (1167/2048) ∧ Real.cos (1167/2048) ≤ (4209979097/5000000000)) ∧ ((5394840499/10000000000) ≤ Real.sin (1167/2048) ∧ Real.sin (1167/2048) ≤ (10789681/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt144 : ((-3176467249/10000000000) ≤ Real.cos (3879/2048) ∧ Real.cos (3879/2048) ≤ (-198529203/625000000)) ∧ ((237052283/250000000) ≤ Real.sin (3879/2048) ∧ Real.sin (3879/2048) ≤ (9482091321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt145 : ((-1998475011/2000000000) ≤ Real.cos (3177/1024) ∧ Real.cos (3177/1024) ≤ (-4996187527/5000000000)) ∧ ((78087329/2000000000) ≤ Real.sin (3177/1024) ∧ Real.sin (3177/1024) ≤ (195218323/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt146 : ((-4776988569/10000000000) ≤ Real.cos (8631/2048) ∧ Real.cos (8631/2048) ≤ (-597123571/1250000000)) ∧ ((-2196309123/2500000000) ≤ Real.sin (8631/2048) ∧ Real.sin (8631/2048) ≤ (-8785236491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt147 : ((5066229763/10000000000) ≤ Real.cos (10739/2048) ∧ Real.cos (10739/2048) ≤ (1266557441/2500000000)) ∧ ((-8621677099/10000000000) ≤ Real.sin (10739/2048) ∧ Real.sin (10739/2048) ≤ (-4310838549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt148 : ((9967183093/10000000000) ≤ Real.cos (6351/1024) ∧ Real.cos (6351/1024) ≤ (4983591547/5000000000)) ∧ ((-809482043/10000000000) ≤ Real.sin (6351/1024) ∧ Real.sin (6351/1024) ≤ (-404741021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt149 : ((1371111271/2000000000) ≤ Real.cos (835/1024) ∧ Real.cos (835/1024) ≤ (1713889089/2500000000)) ∧ ((1820050601/2500000000) ≤ Real.sin (835/1024) ∧ Real.sin (835/1024) ≤ (1456040481/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt150 : ((-868091159/10000000000) ≤ Real.cos (3395/2048) ∧ Real.cos (3395/2048) ≤ (-434045579/5000000000)) ∧ ((311320301/312500000) ≤ Real.sin (3395/2048) ∧ Real.sin (3395/2048) ≤ (9962249633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt151 : ((-1928222453/2500000000) ≤ Real.cos (5021/2048) ∧ Real.cos (5021/2048) ≤ (-7712889811/10000000000)) ∧ ((1591212799/2500000000) ≤ Real.sin (5021/2048) ∧ Real.sin (5021/2048) ≤ (6364851197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt152 : ((-1247671737/1250000000) ≤ Real.cos (6559/2048) ∧ Real.cos (6559/2048) ≤ (-1996274779/2000000000)) ∧ ((-610061601/10000000000) ≤ Real.sin (6559/2048) ∧ Real.sin (6559/2048) ≤ (-762577/12500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt153 : ((-715166043/1000000000) ≤ Real.cos (8019/2048) ∧ Real.cos (8019/2048) ≤ (-7151660429/10000000000)) ∧ ((-6989545987/10000000000) ≤ Real.sin (8019/2048) ∧ Real.sin (8019/2048) ≤ (-3494772993/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt154 : ((-1188456997/10000000000) ≤ Real.cos (9407/2048) ∧ Real.cos (9407/2048) ≤ (-297114249/2500000000)) ∧ ((-1241140919/1250000000) ≤ Real.sin (9407/2048) ∧ Real.sin (9407/2048) ≤ (-9929127351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt155 : ((39283537/78125000) ≤ Real.cos (5365/1024) ∧ Real.cos (5365/1024) ≤ (5028292737/10000000000)) ∧ ((-4321928741/5000000000) ≤ Real.sin (5365/1024) ∧ Real.sin (5365/1024) ≤ (-8643857481/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp156 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (65/128) 65 128 (3491569/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp157 : (((22:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (3576917/16777216) :=
  rpow_hi 22 (by norm_num) (1/2) 64 128 (3576917/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt158 : ((9105219119/10000000000) ≤ Real.cos (11995/2048) ∧ Real.cos (11995/2048) ≤ (113815239/125000000)) ∧ ((-4134608179/10000000000) ≤ Real.sin (11995/2048) ∧ Real.sin (11995/2048) ≤ (-2067304089/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp159 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-((65/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (65/128) 65 128 (853409/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp160 : (((23:ℕ)):ℝ)^(-((1/2):ℝ)) ≤ (1749147/8388608) :=
  rpow_hi 23 (by norm_num) (1/2) 64 128 (1749147/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (33/64) 66 128 (3491003/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp162 : (((21:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1787519/8388608) :=
  rpow_hi 21 (by norm_num) (65/128) 65 128 (1787519/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp163 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-((33/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (33/64) 66 128 (3408261/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((22:ℕ)):ℝ)^(-((65/128):ℝ)) ≤ (1745787/8388608) :=
  rpow_hi 22 (by norm_num) (65/128) 65 128 (1745787/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp165 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp166 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp168 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp169 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp171 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp172 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp174 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp175 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp177 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp178 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 67 128 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 66 128 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 67 128 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 66 128 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 67 128 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 66 128 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 67 128 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 66 128 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 67 128 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 66 128 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp220 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp221 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp222 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp223 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp224 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp225 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp226 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp227 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp228 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp229 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 68 128 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp230 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 67 128 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp231 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 68 128 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp232 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 67 128 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp233 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 68 128 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp234 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 67 128 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp235 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (17/32) 68 128 (3510603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp236 : (((19:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (898075/4194304) :=
  rpow_hi 19 (by norm_num) (67/128) 67 128 (898075/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (56831/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (56831/4096) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19696123709226378527/2048000000000000000) := imul_nn (4921691555559278907/512000000000000000) (19696123709226378527/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (872683/262144) (874005/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6823/2048) (661/262144) (by norm_num) hx2
  have hc2r : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815344079/10000000000) := cos_encl2 _ (6823/2048) (isub (-9824897049/10000000000) (-9815344079/10000000000) (imul_py (-4910068087/5000000000) (-4910052477/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-38087/80000000) (38087/80000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1863333417/10000000000) := sin_encl2 _ (6823/2048) (iadd (-1912862661/10000000000) (-1863333417/10000000000) (imul_py (-1888101041/10000000000) (-1888095037/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-1238081/500000000) (1238081/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9815344079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1863333417/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6909733551/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-686573221/1000000000) := imul_px (-6909733551/10000000000) (-686573221/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1345293619/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-325845639/2500000000) := imul_px (-1345293619/10000000000) (-325845639/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3090266449/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (313426779/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1345293619/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-325845639/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62435234977347882169/4096000000000000000) := imul_nn (7800696555681297389/512000000000000000) (62435234977347882169/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2798747/1048576) (2806629/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2737/1024) (3941/1048576) (by norm_num) hx3
  have hc3r : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2226083753/2500000000) := cos_encl2 _ (2737/1024) (isub (-446917823/500000000) (-2226083753/2500000000) (imul_py (-4460688621/5000000000) (-892131423/1000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8489609/5000000000) (8489609/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4551165613/10000000000) := sin_encl2 _ (2737/1024) (iadd (89681459/200000000) (4551165613/10000000000) (imul_nn (4517603327/10000000000) (1129408809/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-33530377/10000000000) (33530377/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2226083753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4551165613/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5116460983/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1263355991/2500000000) := imul_px (-5116460983/10000000000) (-1263355991/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (159051193/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2605161407/10000000000) := imul_nn (159051193/625000000) (2605161407/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1013097267/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-959578087/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1199525469/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1301778851/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3939224741842752409/204800000000000000) := imul_nn (9843383111125161279/512000000000000000) (3939224741842752409/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (394053/1048576) (403643/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (779/2048) (4795/1048576) (by norm_num) hx4
  have hc4r : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9302246717/10000000000) := cos_encl2 _ (779/2048) (isub (9268194707/10000000000) (9302246717/10000000000) (imul_nn (928517217/1000000000) (4642634627/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16977463/10000000000) (16977463/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (375511097/1000000000) := sin_encl2 _ (779/2048) (iadd (3670151523/10000000000) (375511097/1000000000) (imul_nn (3712611837/10000000000) (116020333/312500000) pt6.2 hd4.1 (by norm_num)) (imul_px (-21230157/5000000000) (21230157/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9302246717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (375511097/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4534796861/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4601023169/10000000000) := imul_nn (4534796861/10000000000) (4601023169/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (89787667/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (464332787/2500000000) := imul_nn (89787667/500000000) (464332787/2500000000) hp4 hs4 (by norm_num)
  have hS4 : (2508602327/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (536373399/2000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2995278809/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3159109999/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9146596600159291669/409600000000000000) := imul_nn (22855627794463404567/1024000000000000000) (9146596600159291669/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (909683/262144) (912525/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3559/1024) (1421/262144) (by norm_num) hx5
  have hc5r : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714749643/5000000000) := cos_encl2 _ (3559/1024) (isub (-4732589039/5000000000) (-4714749643/5000000000) (imul_py (-9447408083/10000000000) (-9447269281/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-3553999/2000000000) (3553999/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1613461459/5000000000) := sin_encl2 _ (3559/1024) (iadd (-1664696963/5000000000) (-1613461459/5000000000) (imul_py (-409772813/1250000000) (-163906717/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-25605711/5000000000) (25605711/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714749643/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1613461459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4180067159/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4112274389/10000000000) := imul_px (-4180067159/10000000000) (-4112274389/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-11487081/78125000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-703642477/5000000000) := imul_px (-11487081/78125000) (-703642477/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-13058319/78125000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-715203697/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1524932441/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (350365009/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20365496479150034659/819200000000000000) := imul_nn (25444776222494345321/1024000000000000000) (20365496479150034659/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (393931/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6149/1024) (395/65536) (by norm_num) hx6
  have hc6r : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9631789903/10000000000) := cos_encl2 _ (6149/1024) (isub (9598498821/10000000000) (9631789903/10000000000) (imul_nn (9615057037/10000000000) (9615231687/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2069777/1250000000) (2069777/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268923551/1000000000) := sin_encl2 _ (6149/1024) (iadd (-1402595839/5000000000) (-268923551/1000000000) (imul_py (-549447709/2000000000) (-2747188643/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-57953133/10000000000) (57953133/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9631789903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-268923551/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (6096617/16000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3877503623/10000000000) := imul_nn (6096617/16000000) (3877503623/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-225859181/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-533782653/5000000000) := imul_px (-225859181/2000000000) (-533782653/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2138920793/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2447096229/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (49454567/1250000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (684259739/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27647004920253282381/1024000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (27647004920253282381/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (971733/524288) (978475/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3809/2048) (3371/524288) (by norm_num) hx7
  have hc7r : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2788892163/10000000000) := cos_encl2 _ (3809/2048) (isub (-116488369/400000000) (-2788892163/10000000000) (imul_py (-712645039/2500000000) (-178157577/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-61629069/10000000000) (61629069/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4801715473/5000000000) := sin_encl2 _ (3809/2048) (iadd (9566576223/10000000000) (4801715473/5000000000) (imul_nn (239622613/250000000) (9585102649/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-18328297/10000000000) (18328297/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2788892163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4801715473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1084105181/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-31954197/312500000) := imul_px (-1084105181/10000000000) (-31954197/312500000) hp7 hc7 (by norm_num)
  have hi7 : (701508111/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1787496783/5000000000) := imul_nn (701508111/2000000000) (1787496783/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (263703903/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (56982477/400000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3903177091/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (851850661/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118176742255257396137/4096000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (118176742255257396137/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3884785/1048576) (3899663/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3801/1024) (7439/1048576) (by norm_num) hx8
  have hc8r : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2094690077/2500000000) := cos_encl2 _ (3801/1024) (isub (-8455577653/10000000000) (-2094690077/2500000000) (imul_py (-2104318723/2500000000) (-8417063069/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-38302761/10000000000) (38302761/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5339174911/10000000000) := sin_encl2 _ (3801/1024) (iadd (-682342691/1250000000) (-5339174911/10000000000) (imul_py (-2699513077/5000000000) (-1079778057/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-29857687/5000000000) (29857687/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2094690077/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5339174911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2941325311/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1433817311/5000000000) := imul_px (-2941325311/10000000000) (-1433817311/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-949428607/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1827335103/10000000000) := imul_px (-949428607/5000000000) (-1827335103/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1886509699/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1443072697/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2004319877/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1215959101/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124870469954645355241/4096000000000000000) := imul_nn (7800696555684592021/256000000000000000) (124870469954645355241/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399515/262144) (1403429/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10949/2048) (1957/262144) (by norm_num) hx9
  have hc9r : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (747785509/1250000000) := cos_encl2 _ (10949/2048) (isub (2930905013/5000000000) (747785509/1250000000) (imul_nn (740245567/1250000000) (2961064781/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-6015451/1000000000) (6015451/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8013379547/10000000000) := sin_encl2 _ (10949/2048) (iadd (-506376611/625000000) (-8013379547/10000000000) (imul_py (-8057814931/10000000000) (-1007198799/1250000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-8842169/2000000000) (8842169/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (747785509/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8013379547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1887992481/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (490039371/2500000000) := imul_nn (1887992481/10000000000) (490039371/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-132735643/500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1290488797/5000000000) := imul_px (-132735643/500000000) (-1290488797/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (741391/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (517084787/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-650392983/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-2329053/156250000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65429106709997660739/2048000000000000000) := imul_nn (3269901090559515511/102400000000000000) (65429106709997660739/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (135449/262144) (139495/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (537/1024) (2023/262144) (by norm_num) hx10
  have hc10r : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (543425929/625000000) := cos_encl2 _ (537/1024) (isub (8617276831/10000000000) (543425929/625000000) (imul_nn (8655916969/10000000000) (4328087363/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-19320069/5000000000) (19320069/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2536929889/5000000000) := sin_encl2 _ (537/1024) (iadd (988021797/2000000000) (2536929889/5000000000) (imul_nn (5006909833/10000000000) (500705893/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-4175053/625000000) (4175053/625000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (543425929/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2536929889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (262872303/1000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (675130959/2500000000) := imul_nn (262872303/1000000000) (675130959/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (753496639/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (78794543/500000000) := imul_nn (753496639/5000000000) (78794543/500000000) hp10 hs10 (by norm_num)
  have hS10 : (657551453/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3217608623/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (171320059/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (356707867/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136274786248454915553/4096000000000000000) := imul_nn (17026255384498180117/512000000000000000) (136274786248454915553/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (963689/524288) (972183/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3781/2048) (4247/524288) (by norm_num) hx11
  have hc11r : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1320614817/5000000000) := cos_encl2 _ (3781/2048) (isub (-349653019/1250000000) (-1320614817/5000000000) (imul_py (-1359635751/5000000000) (-679795571/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-1559053/200000000) (1559053/200000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4822602943/5000000000) := sin_encl2 _ (3781/2048) (iadd (600052199/625000000) (4822602943/5000000000) (imul_nn (962286267/1000000000) (12028973/12500000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11013743/5000000000) (11013743/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1320614817/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4822602943/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-827742441/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-76707503/1000000000) := imul_px (-827742441/10000000000) (-76707503/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (348538463/1250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2854167497/10000000000) := imul_nn (348538463/1250000000) (2854167497/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1802463371/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2450533593/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3644907999/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (856199793/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141219729814152578083/4096000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (141219729814152578083/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (99775/32768) (100321/32768) hx12r (by norm_num)
  have hd12 := dtrig _ (6253/2048) (273/32768) (by norm_num) hx12
  have hc12r : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1244160079/1250000000) := cos_encl2 _ (6253/2048) (isub (-1246041489/1250000000) (-1244160079/1250000000) (imul_py (-4980489561/5000000000) (-4980316711/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-735279/1000000000) (735279/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30173067/312500000) := sin_encl2 _ (6253/2048) (iadd (31981269/400000000) (30173067/312500000) (imul_nn (882519619/10000000000) (3530201/40000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-41493947/5000000000) (41493947/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1244160079/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30173067/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2822285589/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-690960399/2500000000) := imul_px (-2822285589/10000000000) (-690960399/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (27751893/1250000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (17085509/625000000) := imul_nn (27751893/1250000000) (17085509/625000000) hp12 hs12 (by norm_num)
  have hS12 : (-509911109/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-313308003/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3866923143/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4554367109/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14576863693394735933/409600000000000000) := imul_nn (36424845825297966399/1024000000000000000) (14576863693394735933/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (544607/131072) (546849/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (8527/2048) (1121/131072) (by norm_num) hx13
  have hc13r : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-642950981/1250000000) := cos_encl2 _ (8527/2048) (isub (-5289729703/10000000000) (-642950981/1250000000) (imul_py (-5216764173/10000000000) (-2608286689/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-7296553/1000000000) (7296553/1000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697301131/2000000000) := sin_encl2 _ (8527/2048) (iadd (-1715210193/2000000000) (-1697301131/2000000000) (imul_py (-8531434321/10000000000) (-8531122299/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11154161/2500000000) (11154161/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-642950981/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1697301131/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-89875101/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-685268161/5000000000) := imul_px (-89875101/625000000) (-685268161/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1165690483/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2261265749/10000000000) := imul_px (-1165690483/5000000000) (-2261265749/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1228911917/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-67353773/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1535542177/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (28663767/125000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18747533387426941789/512000000000000000) := imul_nn (468465664223161979/12800000000000000) (18747533387426941789/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1358679/262144) (1363369/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10633/2048) (2345/262144) (by norm_num) hx14
  have hc14r : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (469277169/1000000000) := cos_encl2 _ (10633/2048) (isub (4533854629/10000000000) (469277169/1000000000) (imul_nn (2306610433/5000000000) (4613405453/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-79366237/10000000000) (79366237/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2207651841/2500000000) := sin_encl2 _ (10633/2048) (iadd (-1782700093/2000000000) (-2207651841/2500000000) (imul_py (-8872231407/10000000000) (-4435938211/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-20634529/5000000000) (20634529/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (469277169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2207651841/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (581386743/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1228602831/10000000000) := imul_nn (581386743/5000000000) (1228602831/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-466724257/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-566184679/2500000000) := imul_px (-466724257/2000000000) (-566184679/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-323762587/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-227620747/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-199519777/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (7090661/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (601176566323791029/16000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (601176566323791029/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6457233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12593/2048) (9617/1048576) (by norm_num) hx15
  have hc15r : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480570959/2500000000) := cos_encl2 _ (12593/2048) (isub (9897313771/10000000000) (2480570959/2500000000) (imul_nn (1981918081/2000000000) (4955003601/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-6138317/5000000000) (6138317/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2436757/19531250) := sin_encl2 _ (12593/2048) (iadd (-1429454867/10000000000) (-2436757/19531250) (imul_py (-10708523/80000000) (-334627269/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-22722373/2500000000) (22722373/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2480570959/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2436757/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (122479967/500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1254145863/5000000000) := imul_nn (122479967/500000000) (1254145863/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-352888/9765625) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-154393817/5000000000) := imul_px (-352888/9765625) (-154393817/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (4509957/39062500) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (256631279/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-57971821/500000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-28042499/1000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (19686766222256897621/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39392247418414964439/1024000000000000000) := imul_nn (19686766222256897621/512000000000000000) (39392247418414964439/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (394053/524288) (403643/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (779/1024) (4795/524288) (by norm_num) hx16
  have hc16r : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1826575287/2500000000) := cos_encl2 _ (779/1024) (isub (448742873/625000000) (1826575287/2500000000) (imul_nn (7242942093/10000000000) (7243245023/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-504449/80000000) (504449/80000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (435052313/625000000) := sin_encl2 _ (779/1024) (iadd (1365611807/2000000000) (435052313/625000000) (imul_nn (6894303847/10000000000) (1723648049/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-16561203/2500000000) (16561203/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1826575287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (435052313/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1718869617/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1787436541/10000000000) := imul_nn (1718869617/10000000000) (1787436541/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1634642009/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (340584221/2000000000) := imul_nn (1634642009/10000000000) (340584221/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2873418609/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3840486773/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (475205589/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (284499223/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (10058615674732243619/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161014347556109675241/4096000000000000000) := imul_nn (10058615674732243619/256000000000000000) (161014347556109675241/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (834711/524288) (844649/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (205/128) (4969/524288) (by norm_num) hx17
  have hc17r : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-212868079/10000000000) := cos_encl2 _ (205/128) (isub (-804689/20000000) (-212868079/10000000000) (imul_py (-153806599/5000000000) (-307599381/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-47365651/5000000000) (47365651/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998183027/10000000000) := sin_encl2 _ (205/128) (iadd (9757718/9765625) (9998183027/10000000000) (imul_nn (624676167/625000000) (9995267587/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-36443/125000000) (36443/125000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-212868079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9998183027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-3817869/400000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-49392383/10000000000) := imul_px (-3817869/400000000) (-49392383/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (1159224819/5000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2371832637/10000000000) := imul_nn (1159224819/5000000000) (2371832637/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (694492971/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (379109439/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2793655227/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (237145547/625000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (5130771166733759503/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8213135868652390843/204800000000000000) := imul_nn (5130771166733759503/128000000000000000) (8213135868652390843/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (156301/65536) (157555/65536) hx18r (by norm_num)
  have hd18 := dtrig _ (613/256) (627/65536) (by norm_num) hx18
  have hc18r : (-925236981/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7271543731/10000000000) := cos_encl2 _ (613/256) (isub (-925236981/1250000000) (-7271543731/10000000000) (imul_py (-7336887681/10000000000) (-3668275949/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-65008167/10000000000) (65008167/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6724351923/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (429065671/625000000) := sin_encl2 _ (613/256) (iadd (6724351923/10000000000) (429065671/625000000) (imul_nn (6794545841/10000000000) (3397428409/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-35096959/5000000000) (35096959/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-925236981/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7271543731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6724351923/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (429065671/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-341138077/2000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-409558999/2500000000) := imul_px (-341138077/2000000000) (-409558999/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (1514956903/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (790989989/5000000000) := imul_nn (1514956903/10000000000) (790989989/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (1072281499/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1076429197/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (430861213/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (537630873/1000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (41813977943129251299/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20916926453132359027/512000000000000000) := imul_nn (41813977943129251299/1024000000000000000) (20916926453132359027/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1643535/524288) (1653745/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (805/256) (5105/524288) (by norm_num) hx19
  have hc19r : (-2500060739/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999839329/2000000000) := cos_encl2 _ (805/256) (isub (-2500060739/2500000000) (-1999839329/2000000000) (imul_py (-1249994603/1250000000) (-9999482777/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-71533/2500000000) (71533/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2535113/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (67985201/10000000000) := sin_encl2 _ (805/256) (iadd (-2535113/200000000) (67985201/10000000000) (imul_py (-14692961/5000000000) (-29384527/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-760701/78125000) (760701/78125000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2500060739/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1999839329/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2535113/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (67985201/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2242042057/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2190823969/10000000000) := imul_px (-2242042057/10000000000) (-2190823969/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-1420923/500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (7621099/5000000000) := imul_px (-1420923/500000000) (7621099/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-584880279/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-1518623/400000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (428019367/1000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (336971933/625000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (735583/400000000) (23029661/400000000) hM hS19 (by norm_num)
  have e2 := imul_nn (29679214017/5000000000) (7480645283/1000000000) hT hI19 (by norm_num)
  have e3 := icmul (-42598799083/10000000000) (-41625655411/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (8389009263/5000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (527445921/156250000) := iadd (8389009263/5000000000) (527445921/156250000) (iadd (59376817609/10000000000) (15076438871/2000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-16230142157/10000000000) (-263256411/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-2653653973/10000000000) (-259152351/1250000000) hM hI19 (by norm_num)
  have f3 := icmul (-26997537/500000000) (144800881/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-14446525111/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (2667091891/10000000000) := isub (-14446525111/10000000000) (2667091891/10000000000) (isub (-14156923349/10000000000) (2127141151/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (1061180359/10000000000) (44140203/400000000) hM hr19 (by norm_num)
  have u2 := imul_px (-78859839/2000000000) (211481777/10000000000) hT hi19 (by norm_num)
  have hY := iadd (166720291/2500000000) (328746713/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3888473271/1250000000) (-15191353117/5000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (-375101/500000000) (13987211/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-31121773379/10000000000) (-15187602107/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-192762634337/1000000000) (-6017873317/31250000) hm hsq (by norm_num)
  have hwi := imul_nn (1083450317/5000000000) (4335861207/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (421891235369/10000000000) (216090966601/5000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-246437/200000000) (3304403/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (421878913519/10000000000) (54023567751/1250000000) g1 g2 (by norm_num)
  have g3 := imul_px (-486059159/5000000000) (-59341223/1250000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (-18363289/62500000) (2739008607/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-1612533883/2500000000) (307924557/1250000000) g3 g4 (by norm_num)
  have hPR2 : (17970871211/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (35318662143/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (712786927/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (2279847869/1250000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17970871211/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (712786927/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (65/128) (33/64) (56831/4096) (3761431/16777216) (17970871211/10000000000) (712786927/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (56831/4096) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56831/4096) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (19696123709174662317/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (19696123709174662317/2048000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3496017/1048576) (3500975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6833/2048) (2479/1048576) (by norm_num) hx2
  have hc2r : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1961239081/2000000000) := cos_encl2 _ (6833/2048) (isub (-490768849/500000000) (-1961239081/2000000000) (imul_py (-4905399951/5000000000) (-9810772483/10000000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-2288539/5000000000) (2288539/5000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956414263/5000000000) := sin_encl2 _ (6833/2048) (iadd (-979611257/5000000000) (-956414263/5000000000) (imul_py (-968014113/5000000000) (-968011407/5000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-1449643/625000000) (1449643/625000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1961239081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-956414263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-34515191/50000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3429666403/5000000000) := imul_px (-34515191/50000000) (-3429666403/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-688948977/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-334500969/2500000000) := imul_px (-688948977/5000000000) (-334500969/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (15484809/50000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1570333597/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-688948977/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-334500969/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (31217617488622196459/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (31217617488622196459/2048000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1403257/524288) (1407111/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5489/2048) (1927/524288) (by norm_num) hx3
  have hc3r : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8937801537/10000000000) := cos_encl2 _ (5489/2048) (isub (-1121323699/1250000000) (-8937801537/10000000000) (imul_py (-4477112903/5000000000) (-8954165323/10000000000) pt55.1 hd3.1 (by norm_num)) (imul_px (-8181893/5000000000) (8181893/5000000000) pt55.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4485083437/10000000000) := sin_encl2 _ (5489/2048) (iadd (4419231549/10000000000) (4485083437/10000000000) (imul_nn (556517807/1250000000) (445217253/1000000000) pt55.2 hd3.1 (by norm_num)) (imul_nx (-32910907/10000000000) (32910907/10000000000) pt55.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8937801537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4485083437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5134911753/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5072417021/10000000000) := imul_px (-5134911753/10000000000) (-5072417021/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (501604007/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (641833723/2500000000) := imul_nn (501604007/2000000000) (641833723/2500000000) hp3 hs3 (by norm_num)
  have hS3 : (-2037949953/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1931749827/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1130122081/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (153666377/1250000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (39392247418375751049/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (39392247418375751049/2048000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (100909/262144) (103379/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (399/1024) (1235/262144) (by norm_num) hx4
  have hc4r : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4634161279/5000000000) := cos_encl2 _ (399/1024) (isub (4616214019/5000000000) (4634161279/5000000000) (imul_nn (9250323969/10000000000) (9250426627/10000000000) pt56.1 hd4.1 (by norm_num)) (imul_px (-17895931/10000000000) (17895931/10000000000) pt56.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3842212441/10000000000) := sin_encl2 _ (399/1024) (iadd (234688123/625000000) (3842212441/10000000000) (imul_nn (1899295063/5000000000) (3798632283/10000000000) pt56.2 hd4.1 (by norm_num)) (imul_px (-21790079/5000000000) (21790079/5000000000) pt56.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4634161279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3842212441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (903459347/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4584243799/10000000000) := imul_nn (903459347/2000000000) (4584243799/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (91863669/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1900412771/10000000000) := imul_nn (91863669/500000000) (1900412771/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1239673391/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (663123493/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2967395461/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3129743787/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (91465966001489313777/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (91465966001489313777/4096000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3650093/1048576) (3661267/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1785/512) (5587/1048576) (by norm_num) hx5
  have hc5r : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9393508769/10000000000) := cos_encl2 _ (1785/512) (isub (-4714827641/5000000000) (-9393508769/10000000000) (imul_py (-1176456103/1250000000) (-9411515227/10000000000) pt57.1 hd5.1 (by norm_num)) (imul_nx (-9003229/5000000000) (9003229/5000000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832320581/2500000000) := sin_encl2 _ (1785/512) (iadd (-1714812093/5000000000) (-832320581/2500000000) (imul_py (-3379477241/10000000000) (-3379429269/10000000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-10029389/2000000000) (10029389/2000000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9393508769/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-832320581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2082189687/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2048289329/5000000000) := imul_px (-2082189687/5000000000) (-2048289329/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-18932633/125000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-181490581/1250000000) := imul_px (-18932633/125000000) (-181490581/1250000000) hp5 hs5 (by norm_num)
  have hS5 : (-105314537/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-722042343/5000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1452784821/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1677819139/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (101827482395646513551/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (101827482395646513551/4096000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6302641/1048576) (6315087/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6161/1024) (6223/1048576) (by norm_num) hx6
  have hc6r : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9662399193/10000000000) := cos_encl2 _ (6161/1024) (isub (2407740197/2500000000) (9662399193/10000000000) (imul_nn (1205824381/1250000000) (9646764933/10000000000) pt58.1 hd6.1 (by norm_num)) (imul_nx (-781713/500000000) (781713/500000000) pt58.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1288538397/5000000000) := sin_encl2 _ (6161/1024) (iadd (-672906199/2500000000) (-1288538397/5000000000) (imul_py (-329296749/1250000000) (-1317163799/5000000000) pt58.2 hd6.1 (by norm_num)) (imul_px (-14312701/2500000000) (14312701/2500000000) pt58.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9662399193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1288538397/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (119477259/312500000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (60778533/156250000) := imul_nn (119477259/312500000) (60778533/156250000) hp6 hc6 (by norm_num)
  have hi6 : (-216715377/2000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1023040847/10000000000) := imul_px (-216715377/2000000000) (-1023040847/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (133639981/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1222870713/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (2884437/78125000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (163694573/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (110588019680909412949/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (110588019680909412949/4096000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (61145/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (3835/2048) (215/32768) (by norm_num) hx7
  have hc7r : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1454660523/5000000000) := cos_encl2 _ (3835/2048) (isub (-3034681077/10000000000) (-1454660523/5000000000) (imul_py (-2972033049/10000000000) (-1485984537/5000000000) pt59.1 hd7.1 (by norm_num)) (imul_px (-15662007/2500000000) (15662007/2500000000) pt59.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (597977659/625000000) := sin_encl2 _ (3835/2048) (iadd (9528436339/10000000000) (597977659/625000000) (imul_nn (4773968339/5000000000) (1909628441/2000000000) pt59.2 hd7.1 (by norm_num)) (imul_nx (-19500339/10000000000) (19500339/10000000000) pt59.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1454660523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (597977659/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-282424203/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-33334031/312500000) := imul_px (-282424203/2500000000) (-33334031/312500000) hp7 hc7 (by norm_num)
  have hi7 : (436694593/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (35616709/100000000) := imul_nn (436694593/1250000000) (35616709/100000000) hp7 hs7 (by norm_num)
  have hS7 : (252135721/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (689526217/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (96569117/250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (527056149/1250000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (118176742255153622731/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (118176742255153622731/4096000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3899653/1048576) (3914491/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7631/2048) (7419/1048576) (by norm_num) hx8
  have hc8r : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300734551/10000000000) := cos_encl2 _ (7631/2048) (isub (-2094755441/2500000000) (-8300734551/10000000000) (imul_py (-8339982533/10000000000) (-4169886891/5000000000) pt60.1 hd8.1 (by norm_num)) (imul_nx (-39039231/10000000000) (39039231/10000000000) pt60.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5458524759/10000000000) := sin_encl2 _ (7631/2048) (iadd (-1394169697/2500000000) (-5458524759/10000000000) (imul_py (-1379417707/2500000000) (-5517532719/10000000000) pt60.2 hd8.1 (by norm_num)) (imul_nx (-1475199/250000000) (1475199/250000000) pt60.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300734551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5458524759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2914694869/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2840930271/10000000000) := imul_px (-2914694869/10000000000) (-2840930271/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-242485303/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-467045661/2500000000) := imul_px (-242485303/1250000000) (-467045661/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-381230397/2000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1461877837/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (120180141/625000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (587066637/2500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (31217617488635381251/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (31217617488635381251/1024000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1403257/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5489/1024) (1927/262144) (by norm_num) hx9
  have hc9r : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (380890123/625000000) := cos_encl2 _ (5489/1024) (isub (597685887/1000000000) (380890123/625000000) (imul_nn (6035468883/10000000000) (1207126391/2000000000) pt61.1 hd9.1 (by norm_num)) (imul_nx (-58610013/10000000000) (58610013/10000000000) pt61.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7928568753/10000000000) := sin_encl2 _ (5489/1024) (iadd (-8017519089/10000000000) (-7928568753/10000000000) (imul_py (-7973151631/10000000000) (-7972936211/10000000000) pt61.2 hd9.1 (by norm_num)) (imul_px (-22183729/5000000000) (22183729/5000000000) pt61.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (380890123/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7928568753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1925047819/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (39936833/200000000) := imul_nn (1925047819/10000000000) (39936833/200000000) hp9 hc9 (by norm_num)
  have hi9 : (-1313511683/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1276830717/5000000000) := imul_px (-1313511683/5000000000) (-1276830717/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (9447917/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (534963813/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-70414111/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-102697443/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (13085821341989143441/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (13085821341989143441/409600000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (34857/65536) (35863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1105/2048) (503/65536) (by norm_num) hx10
  have hc10r : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (269338337/312500000) := cos_encl2 _ (1105/2048) (isub (2134927901/2500000000) (269338337/312500000) (imul_nn (2144785711/2500000000) (1072424443/1250000000) pt62.1 hd10.1 (by norm_num)) (imul_px (-985781/250000000) (985781/250000000) pt62.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601677369/5000000000) := sin_encl2 _ (1105/2048) (iadd (126787669/250000000) (2601677369/5000000000) (imul_nn (321084693/625000000) (513750641/1000000000) pt62.2 hd10.1 (by norm_num)) (imul_px (-8231041/1250000000) (8231041/1250000000) pt62.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (269338337/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2601677369/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2605061553/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2676922687/10000000000) := imul_nn (2605061553/10000000000) (2676922687/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (386769129/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1616110719/10000000000) := imul_nn (386769129/2500000000) (1616110719/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2623957387/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (6423773/20000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (421467703/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1410715833/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (68137393124175485827/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (68137393124175485827/2048000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1944355/1048576) (1961181/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1907/1024) (8413/1048576) (by norm_num) hx11
  have hc11r : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2797032539/10000000000) := cos_encl2 _ (1907/1024) (isub (-2950820491/10000000000) (-2797032539/10000000000) (imul_py (-2873972767/10000000000) (-2873880263/10000000000) pt63.1 hd11.1 (by norm_num)) (imul_px (-19211931/2500000000) (19211931/2500000000) pt63.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9601173303/10000000000) := sin_encl2 _ (1907/1024) (iadd (9554747743/10000000000) (9601173303/10000000000) (imul_nn (478890319/500000000) (4789057333/5000000000) pt63.2 hd11.1 (by norm_num)) (imul_nx (-23058637/10000000000) (23058637/10000000000) pt63.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2797032539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9601173303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-873194003/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-812323847/10000000000) := imul_px (-873194003/10000000000) (-812323847/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (277492283/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (1420568783/5000000000) := imul_nn (277492283/1000000000) (1420568783/5000000000) hp11 hs11 (by norm_num)
  have hS11 : (218845423/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2399562653/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (904464559/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4251853399/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (141219729814048577353/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (141219729814048577353/4096000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (802565/262144) (806907/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (6287/2048) (2171/262144) (by norm_num) hx12
  have hc12r : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9967976907/10000000000) := cos_encl2 _ (6287/2048) (isub (-9980196063/10000000000) (-9967976907/10000000000) (imul_py (-9974257511/10000000000) (-9973915459/10000000000) pt64.1 hd12.1 (by norm_num)) (imul_px (-742319/1250000000) (742319/1250000000) pt64.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (99959037/1250000000) := sin_encl2 _ (6287/2048) (iadd (158609983/2500000000) (99959037/1250000000) (imul_nn (358521909/5000000000) (71706841/1000000000) pt64.2 hd12.1 (by norm_num)) (imul_nx (-41301943/5000000000) (41301943/5000000000) pt64.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9967976907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (99959037/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2825644629/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2767922479/10000000000) := imul_px (-2825644629/10000000000) (-2767922479/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (44043053/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (226407349/10000000000) := imul_nn (44043053/2500000000) (226407349/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-214976249/2000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-184179913/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (237126903/625000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1119565187/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (145768636933843301769/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (145768636933843301769/4096000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1093695/262144) (1098177/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4281/1024) (2241/262144) (by norm_num) hx13
  have hc13r : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-15613559/31250000) := cos_encl2 _ (4281/1024) (isub (-5143893047/10000000000) (-15613559/31250000) (imul_py (-2535104299/5000000000) (-5070023329/10000000000) pt65.1 hd13.1 (by norm_num)) (imul_nx (-73684449/10000000000) (73684449/10000000000) pt65.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1715135801/2000000000) := sin_encl2 _ (4281/1024) (iadd (-8662681717/10000000000) (-1715135801/2000000000) (imul_py (-8619337839/10000000000) (-8619022883/10000000000) pt65.2 hd13.1 (by norm_num)) (imul_nx (-21671939/5000000000) (21671939/5000000000) pt65.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-15613559/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1715135801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-349589059/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-332823969/2500000000) := imul_px (-349589059/2500000000) (-332823969/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-47098627/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2285026369/10000000000) := imul_px (-47098627/200000000) (-2285026369/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2473237481/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-849827851/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (719549549/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2193234379/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (1874753338741392749/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (1874753338741392749/51200000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2726411/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2667/512) (4597/524288) (by norm_num) hx14
  have hc14r : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2420719631/5000000000) := cos_encl2 _ (2667/512) (isub (4687076467/10000000000) (2420719631/5000000000) (imul_nn (2382083147/5000000000) (952869887/2000000000) pt66.1 hd14.1 (by norm_num)) (imul_nx (-77089827/10000000000) (77089827/10000000000) pt66.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749985103/10000000000) := sin_encl2 _ (2667/512) (iadd (-8833871479/10000000000) (-8749985103/10000000000) (imul_py (-4396048637/5000000000) (-2197939827/2500000000) pt66.2 hd14.1 (by norm_num)) (imul_px (-8354841/2000000000) (8354841/2000000000) pt66.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2420719631/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749985103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1202069473/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (316881279/2500000000) := imul_nn (1202069473/10000000000) (316881279/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-2312773819/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-448812391/2000000000) := imul_px (-2312773819/10000000000) (-448812391/2000000000) hp14 hs14 (by norm_num)
  have hS14 : (-158896001/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-216065293/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-873674721/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-6353447/1250000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (153901200978786332201/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (153901200978786332201/4096000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3228325/524288) (3237723/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12629/2048) (4699/524288) (by norm_num) hx15
  have hc15r : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9942438461/10000000000) := cos_encl2 _ (12629/2048) (isub (396846861/400000000) (9942438461/10000000000) (imul_nn (310362673/312500000) (198640089/200000000) pt67.1 hd15.1 (by norm_num)) (imul_nx (-10434011/10000000000) (10434011/10000000000) pt67.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-21502091/200000000) := sin_encl2 _ (12629/2048) (iadd (-626592549/5000000000) (-21502091/200000000) (imul_py (-291042051/2500000000) (-291030361/2500000000) pt67.2 hd15.1 (by norm_num)) (imul_px (-44508447/5000000000) (44508447/5000000000) pt67.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9942438461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-21502091/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (306938021/1250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (251338669/1000000000) := imul_nn (306938021/1250000000) (251338669/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-31679741/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-66522479/2500000000) := imul_px (-31679741/1000000000) (-66522479/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (7402101/62500000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (260157013/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1190472131/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-79229373/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (78784494836777814851/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19705481196145044501/512000000000000000) := imul_nn (78784494836777814851/2048000000000000000) (19705481196145044501/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (403415/524288) (413225/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1595/2048) (4905/524288) (by norm_num) hx16
  have hc16r : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (448951599/625000000) := cos_encl2 _ (1595/2048) (isub (3525740713/5000000000) (448951599/625000000) (imul_nn (3558598881/5000000000) (55605541/78125000) pt68.1 hd16.1 (by norm_num)) (imul_px (-4107271/625000000) (4107271/625000000) pt68.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3545453757/5000000000) := sin_encl2 _ (1595/2048) (iadd (1739355937/2500000000) (3545453757/5000000000) (imul_nn (7024011927/10000000000) (1404863867/2000000000) pt68.2 hd16.1 (by norm_num)) (imul_px (-66588179/10000000000) (66588179/10000000000) pt68.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (448951599/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3545453757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (844064741/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1757326947/10000000000) := imul_nn (844064741/5000000000) (1757326947/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1665612009/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (433685491/2500000000) := imul_nn (1665612009/10000000000) (433685491/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (1436232821/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3838583051/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (237569939/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (177228059/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (40253586889001347589/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80545422158199608619/2048000000000000000) := imul_nn (40253586889001347589/1024000000000000000) (80545422158199608619/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (422321/262144) (427343/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (3319/2048) (2511/262144) (by norm_num) hx17
  have hc17r : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80438879/2000000000) := cos_encl2 _ (3319/2048) (isub (-593553741/10000000000) (-80438879/2000000000) (imul_py (-497885489/10000000000) (-497862647/10000000000) pt69.1 hd17.1 (by norm_num)) (imul_px (-23917063/2500000000) (23917063/2500000000) pt69.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992366911/10000000000) := sin_encl2 _ (3319/2048) (iadd (9982370523/10000000000) (9992366911/10000000000) (imul_nn (4993569811/5000000000) (2496899453/2500000000) pt69.2 hd17.1 (by norm_num)) (imul_nx (-4769099/10000000000) (4769099/10000000000) pt69.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-80438879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9992366911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-70403299/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-18664461/2000000000) := imul_px (-70403299/5000000000) (-18664461/2000000000) hp17 hc17 (by norm_num)
  have hi17 : (2316237737/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (23704529/100000000) := imul_nn (2316237737/10000000000) (23704529/100000000) hp17 hs17 (by norm_num)
  have hS17 : (682914761/2500000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1872630373/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (558275523/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (947069343/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (20532839671617934393/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4108518935262775937/102400000000000000) := imul_nn (20532839671617934393/512000000000000000) (4108518935262775937/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2520773/1048576) (2540859/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4943/2048) (10043/1048576) (by norm_num) hx18
  have hc18r : (-1505734681/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1480174377/2000000000) := cos_encl2 _ (4943/2048) (isub (-1505734681/2000000000) (-1480174377/2000000000) (imul_py (-3732471921/5000000000) (-933075181/1250000000) pt70.1 hd18.1 (by norm_num)) (imul_px (-63729563/10000000000) (63729563/10000000000) pt70.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3291057291/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3362707263/5000000000) := sin_encl2 _ (4943/2048) (iadd (3291057291/5000000000) (3362707263/5000000000) (imul_nn (6653611957/10000000000) (6653917151/10000000000) pt70.2 hd18.1 (by norm_num)) (imul_nx (-571979/80000000) (571979/80000000) pt70.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1505734681/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1480174377/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3291057291/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3362707263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-867452481/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1667372867/10000000000) := imul_px (-867452481/5000000000) (-1667372867/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1482911667/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1549802257/10000000000) := imul_nn (1482911667/10000000000) (1549802257/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (498377041/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2077887879/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2137144641/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5338079629/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (167335411624954473669/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10463431967343524393/256000000000000000) := imul_nn (167335411624954473669/4096000000000000000) (10463431967343524393/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3307477/1048576) (3328043/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (405/128) (10283/1048576) (by norm_num) hx19
  have hc19r : (-9999678987/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9994791557/10000000000) := cos_encl2 _ (405/128) (isub (-9999678987/10000000000) (-9994791557/10000000000) (imul_py (-9997475637/10000000000) (-9996994907/10000000000) pt71.1 hd19.1 (by norm_num)) (imul_nx (-44067/200000000) (44067/200000000) pt71.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-80680283/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-126627177/10000000000) := sin_encl2 _ (405/128) (iadd (-80680283/2500000000) (-126627177/10000000000) (imul_py (-224679557/10000000000) (-14041797/625000000) pt71.2 hd19.1 (by norm_num)) (imul_nx (-3921663/400000000) (3921663/400000000) pt71.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9999678987/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9994791557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-80680283/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-126627177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-70059863/312500000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1094929407/5000000000) := imul_px (-70059863/312500000) (-1094929407/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (-36176839/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-13872007/5000000000) := imul_px (-36176839/5000000000) (-13872007/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-622580767/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-22394187/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1050483901/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1062067123/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp73 rp74 h1 h2
  have hx20r : (170250460838293327719/4096000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (85165672804891882523/2048000000000000000) := imul_nn (170250460838293327719/4096000000000000000) (85165672804891882523/2048000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (4053729/1048576) (4074783/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (3969/1024) (10527/1048576) (by norm_num) hx20
  have hc20r : (-7489714113/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7354786947/10000000000) := cos_encl2 _ (3969/1024) (isub (-7489714113/10000000000) (-7354786947/10000000000) (imul_py (-3711218777/5000000000) (-3711031753/5000000000) pt72.1 hd20.1 (by norm_num)) (imul_nx (-67276559/10000000000) (67276559/10000000000) pt72.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-1693954057/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6626445927/10000000000) := sin_encl2 _ (3969/1024) (iadd (-1693954057/2500000000) (-6626445927/10000000000) (imul_py (-6701299931/10000000000) (-418810139/625000000) pt72.2 hd20.1 (by norm_num)) (imul_nx (-74516297/10000000000) (74516297/10000000000) pt72.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-7489714113/10000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7354786947/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-1693954057/2500000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6626445927/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-40900279/250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-392343263/2500000000) := imul_px (-40900279/250000000) (-392343263/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-370017827/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-176744849/1250000000) := imul_px (-370017827/2500000000) (-176744849/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-1440586347/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1681343987/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (340233037/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3896376823/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (814400993/10000000000) (709038593/5000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (37765202589/10000000000) (84510877/15625000) hT hI20 (by norm_num)
  have e3 := icmul (-40900279/12500000) (-392343263/125000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (2929690191/5000000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (12058788713/5000000000) := iadd (2929690191/5000000000) (12058788713/5000000000) (iadd (19289801791/5000000000) (27752519233/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2499659989/625000000) (-4665647467/2000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-7491203/39062500) (-659201509/5000000000) hM hI20 (by norm_num)
  have f3 := icmul (-370017827/125000000) (-176744849/62500000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (-5198490483/5000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (8190936793/10000000000) := isub (-5198490483/5000000000) (8190936793/10000000000) (isub (-19338078403/5000000000) (-21410489367/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (47510317/625000000) (805224243/10000000000) hM hr20 (by norm_num)
  have u2 := imul_px (-20545384383/10000000000) (-9809166517/5000000000) hT hi20 (by norm_num)
  have hY := iadd (-19785219311/10000000000) (-18813108791/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-11355019841/5000000000) (-5443666987/2500000000) hT hr20 (by norm_num)
  have v2 := imul_nx (684886289/10000000000) (728472597/10000000000) hM hi20 (by norm_num)
  have hYI := isub (-23438512279/10000000000) (-22459554237/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-964727984667/5000000000) (-1882371307/9765625) hm hsq (by norm_num)
  have hwi := imul_nn (2167930603/10000000000) (4337921143/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (302504223033/10000000000) (9864410933/312500000) hw hr20 (by norm_num)
  have g2 := imul_px (-642043263/10000000000) (-306536453/10000000000) hwi hi20 (by norm_num)
  have hZ := iadd (30186217977/1000000000) (315354613403/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-709688741/10000000000) (-170114593/5000000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (68136843759/2500000000) (285573242027/10000000000) hw hi20 (by norm_num)
  have hZI := isub (-17892683173/625000000) (-136443802111/5000000000) g3 g4 (by norm_num)
  have hPR2 : (16523693859/10000000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (17662082319/5000000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-360049393/10000000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (18773161249/10000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (16523693859/10000000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 20 σ t (65/128) (33/64) (28429/2048) (3664721/16777216) (16523693859/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (56885/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (56885/4096) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp76 rp77 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3942967736620304209/409600000000000000) := imul_nn (9852740598056104503/1024000000000000000) (3942967736620304209/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1750303/524288) (1752801/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3421/1024) (1249/524288) (by norm_num) hx2
  have hc2r : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898727311/5000000000) := cos_encl2 _ (3421/1024) (isub (-2451728021/2500000000) (-4898727311/5000000000) (imul_py (-9802197261/10000000000) (-1960433889/2000000000) pt75.1 hd2.1 (by norm_num)) (imul_nx (-4714823/10000000000) (4714823/10000000000) pt75.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977883039/5000000000) := sin_encl2 _ (3421/1024) (iadd (-250309353/1250000000) (-977883039/5000000000) (imul_py (-98956163/500000000) (-989558821/5000000000) pt75.2 hd2.1 (by norm_num)) (imul_nx (-5837891/2500000000) (5837891/2500000000) pt75.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4898727311/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-977883039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6934535673/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6890430697/10000000000) := imul_px (-6934535673/10000000000) (-6890430697/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-707981931/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-2750933/20000000) := imul_px (-707981931/5000000000) (-2750933/20000000) hp2 hs2 (by norm_num)
  have hS2 : (3065464327/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3109569303/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-707981931/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-2750933/20000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp79 rp80 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12498912008187201623/819200000000000000) := imul_nn (15616224377259601681/1024000000000000000) (12498912008187201623/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2814217/1048576) (2821879/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (43/16) (3831/1048576) (by norm_num) hx3
  have hc3r : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8970507963/10000000000) := cos_encl2 _ (43/16) (isub (-4501310059/5000000000) (-8970507963/10000000000) (imul_py (-898659403/1000000000) (-8986534051/10000000000) pt78.1 hd3.1 (by norm_num)) (imul_px (-2003261/1250000000) (2003261/1250000000) pt78.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4419303749/10000000000) := sin_encl2 _ (43/16) (iadd (1088402239/2500000000) (4419303749/10000000000) (imul_nn (2193220857/5000000000) (4386470991/10000000000) pt78.2 hd3.1 (by norm_num)) (imul_nx (-16416379/5000000000) (16416379/5000000000) pt78.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8970507963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4419303749/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2598833333/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5134862353/10000000000) := imul_px (-2598833333/5000000000) (-5134862353/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (38938679/156250000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1275743477/5000000000) := imul_nn (38938679/156250000) (1275743477/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2132202339/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-40505861/200000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (538055797/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (588010227/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (788593547323555703/40960000000000000) := imul_nn (19705481196125428491/1024000000000000000) (788593547323555703/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (412777/1048576) (422807/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (51/128) (5015/1048576) (by norm_num) hx4
  have hc4r : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2308809781/2500000000) := cos_encl2 _ (51/128) (isub (367920887/400000000) (2308809781/2500000000) (imul_nn (9216577943/10000000000) (2304170839/2500000000) pt81.1 hd4.1 (by norm_num)) (imul_px (-2319471/1250000000) (2319471/1250000000) pt81.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (784773503/2000000000) := sin_encl2 _ (51/128) (iadd (1917831153/5000000000) (784773503/2000000000) (imul_nn (3879742723/10000000000) (1939893549/5000000000) pt81.2 hd4.1 (by norm_num)) (imul_px (-44080417/10000000000) (44080417/10000000000) pt81.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2308809781/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (784773503/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (454946949/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4617620663/10000000000) := imul_nn (454946949/1000000000) (4617620663/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (948585919/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (980967113/5000000000) := imul_nn (948585919/5000000000) (980967113/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (2417267151/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2592327613/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (371660429/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (78448867/250000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1831057512977288123/81920000000000000) := imul_nn (45754710412562504643/2048000000000000000) (1831057512977288123/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3672671/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3581/1024) (5727/1048576) (by norm_num) hx5
  have hc5r : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4677827459/5000000000) := cos_encl2 _ (3581/1024) (isub (-9393812301/10000000000) (-4677827459/5000000000) (imul_py (-9374803523/10000000000) (-585916481/625000000) pt84.1 hd5.1 (by norm_num)) (imul_nx (-9504389/5000000000) (9504389/5000000000) pt84.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3429127799/10000000000) := sin_encl2 _ (3581/1024) (iadd (-706316861/2000000000) (-3429127799/10000000000) (imul_py (-435047751/1250000000) (-217520631/625000000) pt84.2 hd5.1 (by norm_num)) (imul_nx (-51202297/10000000000) (51202297/10000000000) pt84.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4677827459/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3429127799/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-840208441/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4131696113/10000000000) := imul_px (-840208441/2000000000) (-4131696113/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-197421641/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-473247/3125000) := imul_px (-197421641/1250000000) (-473247/3125000) hp5 hs5 (by norm_num)
  have hS5 : (-891887527/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-3078737/20000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (43559697/312500000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (40589107/250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4076969496283541453/163840000000000000) := imul_nn (50937929950657822909/2048000000000000000) (4076969496283541453/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6314887/1048576) (6327417/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6173/1024) (6265/1048576) (by norm_num) hx6
  have hc6r : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9692036691/10000000000) := cos_encl2 _ (6173/1024) (isub (2415434353/2500000000) (9692036691/10000000000) (imul_nn (9676800689/10000000000) (4838486707/5000000000) pt87.1 hd6.1 (by norm_num)) (imul_nx (-15063277/10000000000) (15063277/10000000000) pt87.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463284979/10000000000) := sin_encl2 _ (6173/1024) (iadd (-1289482677/5000000000) (-2463284979/10000000000) (imul_py (-2521147667/10000000000) (-1260551333/5000000000) pt87.2 hd6.1 (by norm_num)) (imul_px (-57817687/10000000000) (57817687/10000000000) pt87.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9692036691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2463284979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (243097301/625000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (395675871/1000000000) := imul_nn (243097301/625000000) (395675871/1000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1052858543/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-198330517/2000000000) := imul_px (-1052858543/10000000000) (-198330517/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1052890881/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (241739021/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (341051761/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (126382339/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5534654941453108227/204800000000000000) := imul_nn (55320279627466940591/2048000000000000000) (5534654941453108227/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (992149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1931/1024) (3477/524288) (by norm_num) hx7
  have hc7r : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3034525319/10000000000) := cos_encl2 _ (1931/1024) (isub (-790176617/2500000000) (-3034525319/10000000000) (imul_py (-1548824977/5000000000) (-3097581833/10000000000) pt90.1 hd7.1 (by norm_num)) (imul_px (-31528257/5000000000) (31528257/5000000000) pt90.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4764337331/5000000000) := sin_encl2 _ (1931/1024) (iadd (4743689631/5000000000) (4764337331/5000000000) (imul_nn (594245151/625000000) (2377032877/2500000000) pt90.2 hd7.1 (by norm_num)) (imul_nx (-10271577/5000000000) (10271577/5000000000) pt90.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3034525319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4764337331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-597317603/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-282409481/2500000000) := imul_px (-597317603/5000000000) (-282409481/2500000000) hp7 hc7 (by norm_num)
  have hi7 : (882947273/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1800750929/5000000000) := imul_nn (882947273/2500000000) (1800750929/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (227786639/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (643876143/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3872840853/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4233413553/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp94 rp95 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23657806419701631079/819200000000000000) := imul_nn (59116443588389476529/2048000000000000000) (23657806419701631079/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1964395/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7659/2048) (3691/524288) (by norm_num) hx8
  have hc8r : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8223920143/10000000000) := cos_encl2 _ (7659/2048) (isub (-8303412139/10000000000) (-8223920143/10000000000) (imul_py (-4131884267/5000000000) (-2065890937/2500000000) pt93.1 hd8.1 (by norm_num)) (imul_nx (-7928721/2000000000) (7928721/2000000000) pt93.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2786429063/5000000000) := sin_encl2 _ (7659/2048) (iadd (-5689351929/10000000000) (-2786429063/5000000000) (imul_py (-5631174801/10000000000) (-2815517627/5000000000) pt93.2 hd8.1 (by norm_num)) (imul_nx (-7272141/1250000000) (7272141/1250000000) pt93.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8223920143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2786429063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2935700703/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2860739353/10000000000) := imul_px (-2935700703/10000000000) (-2860739353/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2011490479/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1938551721/10000000000) := imul_px (-2011490479/10000000000) (-1938551721/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-2024554147/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1572987067/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (930675187/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (286857729/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (24997824016364311847/819200000000000000) := imul_nn (15616224377266197209/512000000000000000) (24997824016364311847/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5643757/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (43/8) (7661/1048576) (by norm_num) hx9
  have hc9r : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1552343727/2500000000) := cos_encl2 _ (43/8) (isub (3047004901/5000000000) (1552343727/2500000000) (imul_nn (307580513/500000000) (123035489/200000000) pt96.1 hd9.1 (by norm_num)) (imul_nx (-28800229/5000000000) (28800229/5000000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244960341/312500000) := sin_encl2 _ (43/8) (iadd (-7928832277/10000000000) (-244960341/312500000) (imul_py (-1970971701/2500000000) (-1576735277/2000000000) pt96.2 hd9.1 (by norm_num)) (imul_px (-44945473/10000000000) (44945473/10000000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1552343727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-244960341/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (998381881/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2069792623/10000000000) := imul_nn (998381881/5000000000) (2069792623/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2642945353/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2568439227/10000000000) := imul_px (-2642945353/10000000000) (-2568439227/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (-5558077/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (124201389/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-781594979/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-54715479/2000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13098255301501704813/409600000000000000) := imul_nn (6546019160870112419/204800000000000000) (13098255301501704813/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (573627/1048576) (589637/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (71/128) (8005/1048576) (by norm_num) hx10
  have hc10r : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8540858119/10000000000) := cos_encl2 _ (71/128) (isub (8460195541/10000000000) (8540858119/10000000000) (imul_nn (4250201487/5000000000) (4250325343/5000000000) pt99.1 hd10.1 (by norm_num)) (imul_px (-40207433/10000000000) (40207433/10000000000) pt99.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5331672159/10000000000) := sin_encl2 _ (71/128) (iadd (650215997/1250000000) (5331672159/10000000000) (imul_nn (5266623329/10000000000) (2633388403/5000000000) pt99.2 hd10.1 (by norm_num)) (imul_px (-64895353/10000000000) (64895353/10000000000) pt99.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8540858119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5331672159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2627650863/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1350428869/5000000000) := imul_nn (2627650863/10000000000) (1350428869/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1615603911/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (42150589/250000000) := imul_nn (1615603911/10000000000) (42150589/250000000) hp10 hs10 (by norm_num)
  have hS10 : (1299930239/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1598831647/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (208502233/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (282489233/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp103 rp104 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27280854518637215151/819200000000000000) := imul_nn (34084882355179125593/1024000000000000000) (27280854518637215151/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960789/1048576) (1977515/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1923/1024) (8363/1048576) (by norm_num) hx11
  have hc11r : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14735771/50000000) := cos_encl2 _ (1923/1024) (isub (-774824361/2500000000) (-14735771/50000000) (imul_py (-30232739/100000000) (-188948609/625000000) pt102.1 hd11.1 (by norm_num)) (imul_px (-9502943/1250000000) (9502943/1250000000) pt102.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9556153847/10000000000) := sin_encl2 _ (1923/1024) (iadd (2376906491/2500000000) (9556153847/10000000000) (imul_nn (4765869161/5000000000) (9532041489/10000000000) pt102.2 hd11.1 (by norm_num)) (imul_nx (-12056179/5000000000) (12056179/5000000000) pt102.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-14735771/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9556153847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-467236859/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-872108211/10000000000) := imul_px (-467236859/5000000000) (-872108211/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2813452609/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2881289961/10000000000) := imul_nn (2813452609/10000000000) (2881289961/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (41634669/250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2325555083/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3647461541/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2146868063/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp106 rp107 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28270782954648235661/819200000000000000) := imul_nn (70643411146796414027/2048000000000000000) (28270782954648235661/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227057/1048576) (3244623/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (395/128) (8783/1048576) (by norm_num) hx12
  have hc12r : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2494876731/2500000000) := cos_encl2 _ (395/128) (isub (-1997835171/2000000000) (-2494876731/2500000000) (imul_py (-9984516517/10000000000) (-4992083131/5000000000) pt105.1 hd12.1 (by norm_num)) (imul_px (-2329669/5000000000) (2329669/5000000000) pt105.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (319947893/5000000000) := sin_encl2 _ (395/128) (iadd (472613223/10000000000) (319947893/5000000000) (imul_nn (556244747/10000000000) (278132131/5000000000) pt105.2 hd12.1 (by norm_num)) (imul_nx (-20907881/2500000000) (20907881/2500000000) pt105.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2494876731/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (319947893/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2883628419/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2825446541/10000000000) := imul_px (-2883628419/10000000000) (-2825446541/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (66904277/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (92361057/5000000000) := imul_nn (66904277/5000000000) (92361057/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1218241659/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-249945729/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (756254019/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (6997591/15625000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2918142883985006611/81920000000000000) := imul_nn (72918945283247368971/2048000000000000000) (2918142883985006611/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2196027/524288) (2205125/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2149/512) (4549/524288) (by norm_num) hx13
  have hc13r : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4850730641/10000000000) := cos_encl2 _ (2149/512) (isub (-2500963967/5000000000) (-4850730641/10000000000) (imul_py (-2463211003/5000000000) (-4926236569/10000000000) pt108.1 hd13.1 (by norm_num)) (imul_nx (-9438241/1250000000) (9438241/1250000000) pt108.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8659247779/10000000000) := sin_encl2 _ (2149/512) (iadd (-8745063833/10000000000) (-8659247779/10000000000) (imul_py (-8702319589/10000000000) (-8701992023/10000000000) pt108.2 hd13.1 (by norm_num)) (imul_nx (-10686061/2500000000) (10686061/2500000000) pt108.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4850730641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8659247779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-346821487/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1318659221/10000000000) := imul_px (-346821487/2500000000) (-1318659221/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1212722807/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2353995259/10000000000) := imul_px (-1212722807/5000000000) (-2353995259/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2605527607/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1818550679/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1355824481/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2124462981/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3753069404880370163/102400000000000000) := imul_nn (937822010295068791/25600000000000000) (3753069404880370163/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5489697/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (669/128) (9249/1048576) (by norm_num) hx14
  have hc14r : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497477177/5000000000) := cos_encl2 _ (669/128) (isub (2420581173/5000000000) (2497477177/5000000000) (imul_nn (4917962689/10000000000) (4918154011/10000000000) pt111.1 hd14.1 (by norm_num)) (imul_nx (-76800343/10000000000) (76800343/10000000000) pt111.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8663275499/10000000000) := sin_encl2 _ (669/128) (iadd (-8750375699/10000000000) (-8663275499/10000000000) (imul_py (-1741398991/2000000000) (-8706656243/10000000000) pt111.2 hd14.1 (by norm_num)) (imul_px (-5422593/1250000000) (5422593/1250000000) pt111.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2497477177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8663275499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (633725587/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (166869803/1250000000) := imul_nn (633725587/5000000000) (166869803/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-2338637537/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2268107929/10000000000) := imul_px (-2338637537/10000000000) (-2268107929/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1338076433/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-96718451/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-7678227/78125000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-35911237/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp115 rp116 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120349559132617243/3200000000000000) := imul_nn (76987159167108033259/2048000000000000000) (120349559132617243/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6494549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6333/1024) (9557/1048576) (by norm_num) hx15
  have hc15r : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (249009707/250000000) := cos_encl2 _ (6333/1024) (isub (9942028003/10000000000) (249009707/250000000) (imul_nn (398040059/400000000) (1243926851/1250000000) pt114.1 hd15.1 (by norm_num)) (imul_nx (-280421/312500000) (280421/312500000) pt114.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-893811621/10000000000) := sin_encl2 _ (6333/1024) (iadd (-107525219/1000000000) (-893811621/10000000000) (imul_py (-984552353/10000000000) (-492255729/5000000000) pt114.2 hd15.1 (by norm_num)) (imul_px (-90699837/10000000000) (90699837/10000000000) pt114.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (249009707/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-893811621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (502655993/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1285881327/5000000000) := imul_nn (502655993/2000000000) (1285881327/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-6940727/250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-225949759/10000000000) := imul_px (-6940727/250000000) (-225949759/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (293800883/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2088170399/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-157555267/1250000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-369594707/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp118 rp119 h1 h2
  have hx16r : (39410962392264019609/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7885935473233042713/204800000000000000) := imul_nn (39410962392264019609/1024000000000000000) (7885935473233042713/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (826437/1048576) (845755/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1633/2048) (9659/1048576) (by norm_num) hx16
  have hc16r : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3525933807/5000000000) := cos_encl2 _ (1633/2048) (isub (6919751029/10000000000) (3525933807/5000000000) (imul_nn (6985661127/10000000000) (1746489379/2500000000) pt117.1 hd16.1 (by norm_num)) (imul_px (-32955049/5000000000) (32955049/5000000000) pt117.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7219517227/10000000000) := sin_encl2 _ (1633/2048) (iadd (7090510801/10000000000) (7219517227/10000000000) (imul_nn (715486223/1000000000) (3577582899/5000000000) pt117.2 hd16.1 (by norm_num)) (imul_px (-64351429/10000000000) (64351429/10000000000) pt117.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3525933807/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7219517227/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (846433819/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (352593549/2000000000) := imul_nn (846433819/5000000000) (352593549/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (433660699/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (225610021/1250000000) := imul_nn (433660699/2500000000) (225610021/1250000000) hp16 hs16 (by norm_num)
  have hS16 : (286807117/1000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (120348067/312500000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (23710033/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1435285461/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp121 rp122 h1 h2
  have hx17r : (20136355539536860351/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32233468215337751847/819200000000000000) := imul_nn (20136355539536860351/512000000000000000) (32233468215337751847/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1708867/1048576) (1728701/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3357/2048) (9917/1048576) (by norm_num) hx17
  have hc17r : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294360197/5000000000) := cos_encl2 _ (3357/2048) (isub (-97182609/1250000000) (-294360197/5000000000) (imul_py (-683105909/10000000000) (-683075357/10000000000) pt120.1 hd17.1 (by norm_num)) (imul_px (-94354963/10000000000) (94354963/10000000000) pt120.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983101569/10000000000) := sin_encl2 _ (3357/2048) (iadd (1246216789/1250000000) (9983101569/10000000000) (imul_nn (9976194847/10000000000) (4988320517/5000000000) pt120.2 hd17.1 (by norm_num)) (imul_nx (-1292107/2000000000) (1292107/2000000000) pt120.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-294360197/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9983101569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-23570259/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-8728739/625000000) := imul_px (-23570259/1250000000) (-8728739/625000000) hp17 hc17 (by norm_num)
  have hi17 : (2365080879/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1210629613/5000000000) := imul_nn (2365080879/10000000000) (1210629613/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (1339754549/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (46393479/125000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2839281539/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3856544687/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp124 rp125 h1 h2
  have hx18r : (10271297338150415387/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1644187974479742581/40960000000000000) := imul_nn (10271297338150415387/256000000000000000) (1644187974479742581/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2540731/1048576) (2560837/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2491/1024) (10053/1048576) (by norm_num) hx18
  have hc18r : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3763762771/5000000000) := cos_encl2 _ (2491/1024) (isub (-1530542339/2000000000) (-3763762771/5000000000) (imul_py (-7590293037/10000000000) (-37949721/50000000) pt123.1 hd18.1 (by norm_num)) (imul_px (-31209329/5000000000) (31209329/5000000000) pt123.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6583334941/10000000000) := sin_encl2 _ (2491/1024) (iadd (6437495077/10000000000) (6583334941/10000000000) (imul_nn (3255132701/5000000000) (813820577/1250000000) pt123.2 hd18.1 (by norm_num)) (imul_nx (-2910813/400000000) (2910813/400000000) pt123.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3763762771/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6583334941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1803762479/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-346927641/2000000000) := imul_px (-1803762479/10000000000) (-346927641/2000000000) hp18 hc18 (by norm_num)
  have hi18 : (1483452277/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (193963477/1250000000) := imul_nn (1483452277/10000000000) (193963477/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (875746619/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (395368023/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (540341727/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5408252503/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp127 rp128 h1 h2
  have hx19r : (83707455738695971071/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4187360283248347709/102400000000000000) := imul_nn (83707455738695971071/2048000000000000000) (4187360283248347709/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3327829/1048576) (3348651/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (815/256) (10411/1048576) (by norm_num) hx19
  have hc19r : (-624709361/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997303887/2000000000) := cos_encl2 _ (815/256) (isub (-624709361/625000000) (-1997303887/2000000000) (imul_py (-9991180837/10000000000) (-4995344187/5000000000) pt126.1 hd19.1 (by norm_num)) (imul_nx (-4168939/10000000000) (4168939/10000000000) pt126.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-519086957/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-320667317/10000000000) := sin_encl2 _ (815/256) (iadd (-519086957/10000000000) (-320667317/10000000000) (imul_py (-209943743/5000000000) (-104966697/2500000000) pt126.2 hd19.1 (by norm_num)) (imul_nx (-99199471/10000000000) (99199471/10000000000) pt126.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-624709361/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1997303887/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-519086957/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-320667317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2293092101/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2238962283/10000000000) := imul_px (-2293092101/10000000000) (-2238962283/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-119086799/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-35946559/5000000000) := imul_px (-119086799/10000000000) (-35946559/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-708672741/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-32765271/1250000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4203647017/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1067271877/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp130 rp131 h1 h2
  have hx20r : (85165672804839630021/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34082446076233949399/819200000000000000) := imul_nn (85165672804839630021/2048000000000000000) (34082446076233949399/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1018579/262144) (1023789/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (3989/1024) (2605/262144) (by norm_num) hx20
  have hc20r : (-3679082993/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7221764939/10000000000) := cos_encl2 _ (3989/1024) (isub (-3679082993/5000000000) (-7221764939/10000000000) (imul_py (-3645072719/5000000000) (-7289785487/10000000000) pt129.1 hd20.1 (by norm_num)) (imul_nx (-17005137/2500000000) (17005137/2500000000) pt129.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-691742633/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6772199833/10000000000) := sin_encl2 _ (3989/1024) (iadd (-691742633/1000000000) (-6772199833/10000000000) (imul_py (-6844982067/10000000000) (-26736891/39062500) pt129.2 hd20.1 (by norm_num)) (imul_nx (-72444263/10000000000) (72444263/10000000000) pt129.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3679082993/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7221764939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-691742633/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6772199833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1645337011/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1577479691/10000000000) := imul_px (-1645337011/10000000000) (-1577479691/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1546784563/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-92454959/625000000) := imul_px (-1546784563/10000000000) (-92454959/625000000) hp20 hs20 (by norm_num)
  have hS20 : (-3062682493/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1839601859/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1328431227/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3857080041/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp133 rp134 h1 h2
  have hx21r : (86552728382012412349/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (216484573587434929/5120000000000000) := imul_nn (86552728382012412349/2048000000000000000) (216484573587434929/5120000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (149519/32768) (150193/32768) hx21r (by norm_num)
  have hd21 := dtrig _ (4683/1024) (337/32768) (by norm_num) hx21
  have hc21r : (-297766453/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1285058477/10000000000) := cos_encl2 _ (4683/1024) (isub (-297766453/2000000000) (-1285058477/10000000000) (imul_py (-1386982047/10000000000) (-277381739/2000000000) pt132.1 hd21.1 (by norm_num)) (imul_nx (-50925109/5000000000) (50925109/5000000000) pt132.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4958805631/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888558901/10000000000) := sin_encl2 _ (4683/1024) (iadd (-4958805631/5000000000) (-9888558901/10000000000) (imul_py (-198066939/200000000) (-9902823213/10000000000) pt132.2 hd21.1 (by norm_num)) (imul_nx (-1783039/1250000000) (1783039/1250000000) pt132.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-297766453/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1285058477/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4958805631/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9888558901/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-162445021/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-10953251/400000000) := imul_px (-162445021/5000000000) (-10953251/400000000) hp21 hc21 (by norm_num)
  have hi21 : (-1082100789/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-421427779/2000000000) := imul_px (-1082100789/5000000000) (-421427779/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-677514507/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1056716567/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (123165219/2500000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (874970573/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (104020537/1000000000) (423446567/2500000000) hM hS21 (by norm_num)
  have e2 := imul_nn (213712403/312500000) (24303076683/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (-3411345441/5000000000) (-230018271/400000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (132038923/1250000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (632700193/312500000) := iadd (132038923/1250000000) (632700193/312500000) (iadd (3939501133/5000000000) (25996862951/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-2352320113/500000000) (-29337300081/10000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-874970573/10000000000) (-60620381/2500000000) hM hI21 (by norm_num)
  have f3 := icmul (-22724116569/5000000000) (-8849983359/2000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (-2554003941/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (1698590363/1000000000) := isub (-2554003941/10000000000) (1698590363/1000000000) (isub (-1462622523/312500000) (-7115582377/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (13477633/1000000000) (162445021/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-93925939/31250000) (-29249927561/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-598430483/200000000) (-1454374127/500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-4512053233/10000000000) (-3801147127/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (32409607/312500000) (1082100789/10000000000) hM hi21 (by norm_num)
  have hYI := isub (-2797077011/5000000000) (-4838254551/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1931287685037/10000000000) (-482344766259/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (108499527/500000000) hT h2s (by norm_num)
  have g1 := imul_nx (52832432933/10000000000) (62745613711/10000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-1834491/39062500) (0) hwi hi21 (by norm_num)
  have hZ := iadd (52362803237/10000000000) (62745613711/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-2203151/312500000) (0) hwi hr21 (by norm_num)
  have g4 := imul_nx (406546967113/10000000000) (417969585553/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-83608017277/2000000000) (-406546967113/10000000000) g3 g4 (by norm_num)
  have hPR2 : (3161568311/2000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (17728079391/5000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-896882949/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (9084849513/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3161568311/2000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 21 σ t (1/2) (65/128) (56885/4096) (3661091/16777216) (3161568311/2000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (65/128)) (h3 : (56885/4096) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56885/4096) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-63/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2949803/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_mid 2 (by norm_num) rp76 rp77 h1 h2
  have hx2r : (3942967736609951139/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (3942967736609951139/409600000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3505599/1048576) (3510849/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1713/512) (2625/1048576) (by norm_num) hx2
  have hc2r : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9787311787/10000000000) := cos_encl2 _ (1713/512) (isub (-9797491047/10000000000) (-9787311787/10000000000) (imul_py (-244810419/250000000) (-4896193037/5000000000) pt135.1 hd2.1 (by norm_num)) (imul_nx (-5074287/10000000000) (5074287/10000000000) pt135.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2002441127/10000000000) := sin_encl2 _ (1713/512) (iadd (-256434507/1250000000) (-2002441127/10000000000) (imul_py (-253370221/1250000000) (-405391083/2000000000) pt135.2 hd2.1 (by norm_num)) (imul_nx (-1532143/625000000) (1532143/625000000) pt135.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9787311787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2002441127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-865984249/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-1376659473/2000000000) := imul_px (-865984249/1250000000) (-1376659473/2000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1450612973/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-704146247/5000000000) := imul_px (-1450612973/10000000000) (-704146247/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (384015751/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (623340527/2000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1450612973/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-704146247/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9603547/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_mid 3 (by norm_num) rp79 rp80 h1 h2
  have hx3r : (6249456004083242053/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (6249456004083242053/409600000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2821811/1048576) (2829645/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5519/2048) (3917/1048576) (by norm_num) hx3
  have hc3r : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9002277713/10000000000) := cos_encl2 _ (5519/2048) (isub (-2258654929/2500000000) (-9002277713/10000000000) (imul_py (-9018480177/10000000000) (-2254604313/2500000000) pt136.1 hd3.1 (by norm_num)) (imul_px (-16139539/10000000000) (16139539/10000000000) pt136.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4354223061/10000000000) := sin_encl2 _ (5519/2048) (iadd (857363017/2000000000) (4354223061/10000000000) (imul_nn (540063/1250000) (2160267073/5000000000) pt136.2 hd3.1 (by norm_num)) (imul_nx (-6737783/2000000000) (6737783/2000000000) pt136.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9002277713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4354223061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5216141647/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5153047867/10000000000) := imul_px (-5216141647/10000000000) (-5153047867/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (98153663/400000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (251391259/1000000000) := imul_nn (98153663/400000000) (251391259/1000000000) hp3 hs3 (by norm_num)
  have hS3 : (-2144015639/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-127271577/625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (501614301/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (8637657/78125000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2074561/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4194305/8388608) := rpow_mid 4 (by norm_num) rp82 rp83 h1 h2
  have hx4r : (7885935473225192583/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (7885935473225192583/409600000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (211325/524288) (216195/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (835/2048) (2435/524288) (by norm_num) hx4
  have hc4r : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (367948349/400000000) := cos_encl2 _ (835/2048) (isub (1145222313/1250000000) (367948349/400000000) (imul_nn (2295048527/2500000000) (9180293121/10000000000) pt137.1 hd4.1 (by norm_num)) (imul_px (-4603901/2500000000) (4603901/2500000000) pt137.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (801552429/2000000000) := sin_encl2 _ (835/2048) (iadd (3922445583/10000000000) (801552429/2000000000) (imul_nn (3965082481/10000000000) (3965125247/10000000000) pt137.2 hd4.1 (by norm_num)) (imul_px (-21318449/5000000000) (21318449/5000000000) pt137.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (367948349/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (801552429/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4531542867/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (229967773/500000000) := imul_nn (4531542867/10000000000) (229967773/500000000) hp4 hc4 (by norm_num)
  have hi4 : (1940096051/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (2003881551/10000000000) := imul_nn (1940096051/10000000000) (2003881551/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (596881807/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (640752557/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2943324653/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3109501647/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7409247/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3751501/8388608) := rpow_mid 5 (by norm_num) rp85 rp86 h1 h2
  have hx5r : (18310575129752140959/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (18310575129752140959/819200000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3671919/1048576) (3683473/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7183/2048) (5777/1048576) (by norm_num) hx5
  have hc5r : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318778741/10000000000) := cos_encl2 _ (7183/2048) (isub (-9358327121/10000000000) (-9318778741/10000000000) (imul_py (-2334655949/2500000000) (-4669241033/5000000000) pt138.1 hd5.1 (by norm_num)) (imul_nx (-788133/400000000) (788133/400000000) pt138.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-11015067/31250000) := sin_encl2 _ (7183/2048) (iadd (-906943927/2500000000) (-11015067/31250000) (imul_py (-3576325713/10000000000) (-715254287/2000000000) pt138.2 hd5.1 (by norm_num)) (imul_nx (-10289999/2000000000) (10289999/2000000000) pt138.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318778741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-11015067/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4185172743/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4115410651/10000000000) := imul_px (-4185172743/10000000000) (-4115410651/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-101399453/625000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-311330231/2000000000) := imul_px (-101399453/625000000) (-311330231/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-359529103/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1552400423/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (264186681/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (388212623/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3377029/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (856159/2097152) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (20384847481396955617/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (20384847481396955617/819200000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3163539/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6185/1024) (3181/524288) (by norm_num) hx6
  have hc6r : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860230201/5000000000) := cos_encl2 _ (6185/1024) (isub (9691066909/10000000000) (4860230201/5000000000) (imul_nn (2426418583/2500000000) (9705852979/10000000000) pt139.1 hd6.1 (by norm_num)) (imul_nx (-14607423/10000000000) (14607423/10000000000) pt139.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-469728543/2000000000) := sin_encl2 _ (6185/1024) (iadd (-308307901/1250000000) (-469728543/2000000000) (imul_py (-2407575119/10000000000) (-601882701/2500000000) pt139.2 hd6.1 (by norm_num)) (imul_px (-58888089/10000000000) (58888089/10000000000) pt139.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860230201/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469728543/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3901364087/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (793672529/2000000000) := imul_nn (3901364087/10000000000) (793672529/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1006929719/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-472750339/5000000000) := imul_px (-1006929719/10000000000) (-472750339/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (525929643/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1207981111/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (157001843/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (303674907/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (6245517/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3170597/8388608) := rpow_mid 7 (by norm_num) rp91 rp92 h1 h2
  have hx7r : (22138619765791669883/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (22138619765791669883/819200000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1983841/1048576) (1997471/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (243/128) (6815/1048576) (by norm_num) hx7
  have hc7r : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1578251137/5000000000) := cos_encl2 _ (243/128) (isub (-3279641337/10000000000) (-1578251137/5000000000) (imul_py (-321810579/1000000000) (-3218037821/10000000000) pt140.1 hd7.1 (by norm_num)) (imul_px (-61535547/10000000000) (61535547/10000000000) pt140.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (296529879/312500000) := sin_encl2 _ (243/128) (iadd (2361731337/2500000000) (296529879/312500000) (imul_nn (9467840753/10000000000) (9468040723/10000000000) pt140.2 hd7.1 (by norm_num)) (imul_nx (-4183081/2000000000) (4183081/2000000000) pt140.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1578251137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (296529879/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-619794189/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-146880661/1250000000) := imul_px (-619794189/5000000000) (-146880661/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (879182411/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1793244829/5000000000) := imul_nn (879182411/2500000000) (1793244829/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (432065097/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (620458467/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (383073333/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (262114967/625000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2918027/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (1482911/4194304) := rpow_mid 8 (by norm_num) rp94 rp95 h1 h2
  have hx8r : (23657806419680856677/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (23657806419680856677/819200000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (245525/65536) (246443/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (7687/2048) (459/65536) (by norm_num) hx8
  have hc8r : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8145581999/10000000000) := cos_encl2 _ (7687/2048) (isub (-8226237013/10000000000) (-8145581999/10000000000) (imul_py (-4093004947/5000000000) (-4092904559/5000000000) pt141.1 hd8.1 (by norm_num)) (imul_nx (-40227119/10000000000) (40227119/10000000000) pt141.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5686152289/10000000000) := sin_encl2 _ (7687/2048) (iadd (-725119907/1250000000) (-5686152289/10000000000) (imul_py (-5743626209/10000000000) (-717935667/1250000000) pt141.2 hd8.1 (by norm_num)) (imul_nx (-57333047/10000000000) (57333047/10000000000) pt141.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8145581999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5686152289/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-727103791/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-566697793/2000000000) := imul_px (-727103791/2500000000) (-566697793/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-2050949643/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1977961767/10000000000) := imul_px (-2050949643/10000000000) (-1977961767/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-204428497/1000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1592572031/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1779783687/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (443175541/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (687153/2097152) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (699051/2097152) := rpow_mid 9 (by norm_num) rp97 rp98 h1 h2
  have hx9r : (6249456004085881517/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (6249456004085881517/204800000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2821811/524288) (2829645/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5519/1024) (3917/524288) (by norm_num) hx9
  have hc9r : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6324818583/10000000000) := cos_encl2 _ (5519/1024) (isub (3104100203/5000000000) (6324818583/10000000000) (imul_nn (195825689/312500000) (6266596941/10000000000) pt142.1 hd9.1 (by norm_num)) (imul_nx (-29110821/5000000000) (29110821/5000000000) pt142.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3872947271/5000000000) := sin_encl2 _ (5519/1024) (iadd (-1567949717/2000000000) (-3872947271/5000000000) (imul_py (-7792930309/10000000000) (-3896356409/5000000000) pt142.2 hd9.1 (by norm_num)) (imul_px (-11704569/2500000000) (11704569/2500000000) pt142.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6324818583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3872947271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (406835893/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2108273867/10000000000) := imul_nn (406835893/2000000000) (2108273867/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-104530031/400000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1269010227/5000000000) := imul_px (-104530031/400000000) (-1269010227/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (-2021101/2000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (128925459/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-52091693/625000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-322142749/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5210833/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (331589/1048576) := rpow_mid 10 (by norm_num) rp100 rp101 h1 h2
  have hx10r : (2619651060298261247/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (2619651060298261247/81920000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (294769/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1167/2048) (3983/524288) (by norm_num) hx10
  have hc10r : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4230471317/5000000000) := cos_encl2 _ (1167/2048) (isub (4189365389/5000000000) (4230471317/5000000000) (imul_nn (4209857609/5000000000) (4209979097/5000000000) pt143.1 hd10.1 (by norm_num)) (imul_px (-1024611/250000000) (1024611/250000000) pt143.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5458806667/10000000000) := sin_encl2 _ (1167/2048) (iadd (5330718653/10000000000) (5458806667/10000000000) (imul_nn (269734241/500000000) (10789681/20000000) pt143.2 hd10.1 (by norm_num)) (imul_px (-63966167/10000000000) (63966167/10000000000) pt143.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4230471317/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5458806667/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (520469747/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2675586231/10000000000) := imul_nn (520469747/2000000000) (2675586231/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (827833553/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (10788919/62500000) := imul_nn (827833553/5000000000) (10788919/62500000) hp10 hs10 (by norm_num)
  have hS10 : (259224323/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3191288067/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (411100009/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1404084291/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1241159/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (5058523/16777216) := rpow_mid 11 (by norm_num) rp103 rp104 h1 h2
  have hx11r : (13640427259308203309/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (13640427259308203309/409600000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1977503/1048576) (1994593/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3879/2048) (8545/1048576) (by norm_num) hx11
  have hc11r : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1549545409/5000000000) := cos_encl2 _ (3879/2048) (isub (-1626869103/5000000000) (-1549545409/5000000000) (imul_py (-3176467249/10000000000) (-127054471/400000000) pt144.1 hd11.1 (by norm_num)) (imul_px (-77270957/10000000000) (77270957/10000000000) pt144.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (475398841/500000000) := sin_encl2 _ (3879/2048) (iadd (4727945487/5000000000) (475398841/500000000) (imul_nn (9481776473/10000000000) (9482091321/10000000000) pt144.2 hd11.1 (by norm_num)) (imul_nx (-25885499/10000000000) (25885499/10000000000) pt144.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1549545409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (475398841/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-981039379/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-917068591/10000000000) := imul_px (-981039379/10000000000) (-917068591/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2798143431/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (573352807/2000000000) := imul_nn (2798143431/10000000000) (573352807/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (1611203851/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (568554869/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3620343449/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2135424163/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4750047/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (151349/524288) := rpow_mid 12 (by norm_num) rp106 rp107 h1 h2
  have hx12r : (28270782954627415751/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (28270782954627415751/819200000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3244611/1048576) (3261885/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3177/1024) (8637/1048576) (by norm_num) hx12
  have hc12r : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988820099/10000000000) := cos_encl2 _ (3177/1024) (isub (-9995591037/10000000000) (-9988820099/10000000000) (imul_py (-1998475011/2000000000) (-9992036081/10000000000) pt145.1 hd12.1 (by norm_num)) (imul_px (-1607991/5000000000) (1607991/5000000000) pt145.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472742691/10000000000) := sin_encl2 _ (3177/1024) (iadd (61623471/2000000000) (472742691/10000000000) (imul_nn (1952117/50000000) (195218323/5000000000) pt145.2 hd12.1 (by norm_num)) (imul_nx (-16461209/2000000000) (16461209/2000000000) pt145.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9988820099/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (472742691/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-721370081/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2828083333/10000000000) := imul_px (-721370081/2500000000) (-2828083333/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (21808921/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (136469143/10000000000) := imul_nn (21808921/2500000000) (136469143/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1274276473/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-553863857/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3707579133/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4407317469/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4560845/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4653165/16777216) := rpow_mid 13 (by norm_num) rp109 rp110 h1 h2
  have hx13r : (29181428839829234823/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (29181428839829234823/819200000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4410165/1048576) (4427979/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8631/2048) (8907/1048576) (by norm_num) hx13
  have hc13r : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-940438223/2000000000) := cos_encl2 _ (8631/2048) (isub (-4851613681/10000000000) (-940438223/2000000000) (imul_py (-4776988569/10000000000) (-4776816227/10000000000) pt146.1 hd13.1 (by norm_num)) (imul_nx (-9328139/1250000000) (9328139/1250000000) pt146.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8744342001/10000000000) := sin_encl2 _ (8631/2048) (iadd (-1765162807/2000000000) (-8744342001/10000000000) (imul_py (-2196309123/2500000000) (-1098114943/1250000000) pt146.2 hd13.1 (by norm_num)) (imul_nx (-40577543/10000000000) (40577543/10000000000) pt146.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-940438223/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8744342001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1345596253/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-255655823/2000000000) := imul_px (-1345596253/10000000000) (-255655823/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1223920851/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-475425583/2000000000) := imul_px (-1223920851/5000000000) (-475425583/2000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1309936363/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-458035743/2500000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1259737431/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1015094777/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (1098099/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2241951/8388608) := rpow_mid 14 (by norm_num) rp112 rp113 h1 h2
  have hx14r : (375306940487776483/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (375306940487776483/10240000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5489043/1048576) (5507693/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10739/2048) (9325/1048576) (by norm_num) hx14
  have hc14r : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5142902451/10000000000) := cos_encl2 _ (10739/2048) (isub (2494678371/5000000000) (5142902451/10000000000) (imul_nn (5066029429/10000000000) (1266557441/2500000000) pt147.1 hd14.1 (by norm_num)) (imul_nx (-76672687/10000000000) (76672687/10000000000) pt147.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2144070531/2500000000) := sin_encl2 _ (10739/2048) (iadd (-8666731147/10000000000) (-2144070531/2500000000) (imul_py (-8621677099/10000000000) (-2155334043/2500000000) pt147.2 hd14.1 (by norm_num)) (imul_px (-1407939/312500000) (1407939/312500000) pt147.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5142902451/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2144070531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (653124767/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1374499237/10000000000) := imul_nn (653124767/5000000000) (1374499237/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1158141289/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2245332437/10000000000) := imul_px (-1158141289/5000000000) (-2245332437/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-164202899/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-91528747/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-1056545147/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-215142883/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4241171/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (4331861/16777216) := rpow_mid 15 (by norm_num) rp115 rp116 h1 h2
  have hx15r : (30809487137929160167/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (30809487137929160167/819200000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3246983/524288) (3256441/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6351/1024) (4729/524288) (by norm_num) hx15
  have hc15r : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987242251/5000000000) := cos_encl2 _ (6351/1024) (isub (9959476231/10000000000) (4987242251/5000000000) (imul_nn (9966777639/10000000000) (4983591547/5000000000) pt148.1 hd15.1 (by norm_num)) (imul_nx (-228169/312500000) (228169/312500000) pt148.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-719546599/10000000000) := sin_encl2 _ (6351/1024) (iadd (-899384557/10000000000) (-719546599/10000000000) (imul_py (-809482043/10000000000) (-809449113/10000000000) pt148.2 hd15.1 (by norm_num)) (imul_px (-44951257/5000000000) (44951257/5000000000) pt148.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4987242251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-719546599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2517690763/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (515080457/2000000000) := imul_nn (2517690763/10000000000) (515080457/2000000000) hp15 hc15 (by norm_num)
  have hi15 : (-116110113/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-22737087/1250000000) := imul_px (-116110113/5000000000) (-22737087/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (1204067571/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (42355171/200000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1288765373/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-397039579/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (2052213/8388608) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2097153/8388608) := rpow_mid 16 (by norm_num) rp118 rp119 h1 h2
  have hx16r : (15771870946455652717/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2465524521252521133/64000000000000000) := imul_nn (15771870946455652717/409600000000000000) (2465524521252521133/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (845301/1048576) (864779/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (835/1024) (9739/1048576) (by norm_num) hx16
  have hc16r : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6923173669/10000000000) := cos_encl2 _ (835/1024) (isub (1696910837/2500000000) (6923173669/10000000000) (imul_nn (6855260661/10000000000) (1713889089/2500000000) pt149.1 hd16.1 (by norm_num)) (imul_px (-67617313/10000000000) (67617313/10000000000) pt149.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835968919/2500000000) := sin_encl2 _ (835/1024) (iadd (7216215123/10000000000) (1835968919/2500000000) (imul_nn (3639944197/5000000000) (1456040481/2000000000) pt149.2 hd16.1 (by norm_num)) (imul_px (-63673271/10000000000) (63673271/10000000000) pt149.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6923173669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1835968919/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (830274219/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1730794243/10000000000) := imul_nn (830274219/5000000000) (1730794243/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (88269773/500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (367193959/2000000000) := imul_nn (88269773/500000000) (367193959/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (2864616009/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3848552793/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (476630087/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (179866277/1250000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3979993/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (4069075/16777216) := rpow_mid 17 (by norm_num) rp121 rp122 h1 h2
  have hx17r : (8058367053829218763/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (10077739864811143827/256000000000000000) := imul_nn (8058367053829218763/204800000000000000) (10077739864811143827/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1728433/1048576) (1748047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3395/2048) (9807/1048576) (by norm_num) hx17
  have hc17r : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774879417/10000000000) := cos_encl2 _ (3395/2048) (isub (-240316233/2500000000) (-774879417/10000000000) (imul_py (-868091159/10000000000) (-86805319/1000000000) pt150.1 hd17.1 (by norm_num)) (imul_px (-93173773/10000000000) (93173773/10000000000) pt150.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246296077/1250000000) := sin_encl2 _ (3395/2048) (iadd (1244211867/1250000000) (1246296077/1250000000) (imul_nn (9961813919/10000000000) (9962249633/10000000000) pt150.2 hd17.1 (by norm_num)) (imul_nx (-8118983/10000000000) (8118983/10000000000) pt150.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-774879417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1246296077/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-233141131/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-91910799/5000000000) := imul_px (-233141131/10000000000) (-91910799/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2361275921/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2418171029/10000000000) := imul_nn (2361275921/10000000000) (2418171029/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1315737439/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (732946239/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (354738251/1250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (771420249/2000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3866131/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1977215/8388608) := rpow_mid 18 (by norm_num) rp124 rp125 h1 h2
  have hx18r : (4110469936196745431/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (514052617141992121/12800000000000000) := imul_nn (4110469936196745431/102400000000000000) (514052617141992121/12800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2560689/1048576) (2580815/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5021/2048) (10063/1048576) (by norm_num) hx18
  have hc18r : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-306058091/400000000) := cos_encl2 _ (5021/2048) (isub (-7773972173/10000000000) (-306058091/400000000) (imul_py (-1928222453/2500000000) (-1928133659/2500000000) pt151.1 hd18.1 (by norm_num)) (imul_px (-61082361/10000000000) (61082361/10000000000) pt151.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6438870449/10000000000) := sin_encl2 _ (5021/2048) (iadd (1258107769/2000000000) (6438870449/10000000000) (imul_nn (6364558097/10000000000) (6364851197/10000000000) pt151.2 hd18.1 (by norm_num)) (imul_nx (-18504813/2500000000) (18504813/2500000000) pt151.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-306058091/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6438870449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-229042983/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-881597901/5000000000) := imul_px (-229042983/1250000000) (-881597901/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (22649809/156250000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1517657189/10000000000) := imul_nn (22649809/156250000) (1517657189/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (399565507/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1901535393/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (535936723/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2687379217/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1880713/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (15035/65536) := rpow_mid 19 (by norm_num) rp127 rp128 h1 h2
  have hx19r : (33498882265965882123/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1309171181112276769/32000000000000000) := imul_nn (33498882265965882123/819200000000000000) (1309171181112276769/32000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1673935/524288) (1684273/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6559/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4987437071/5000000000) := cos_encl2 _ (6559/2048) (isub (-4993694273/5000000000) (-4987437071/5000000000) (imul_py (-1247671737/1250000000) (-1247611099/1250000000) pt152.1 hd19.1 (by norm_num)) (imul_nx (-120293/200000000) (120293/200000000) pt152.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102324947/2000000000) := sin_encl2 _ (6559/2048) (iadd (-44279301/625000000) (-102324947/2000000000) (imul_py (-610061601/10000000000) (-12200639/200000000) pt152.2 hd19.1 (by norm_num)) (imul_nx (-19681443/2000000000) (19681443/2000000000) pt152.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4987437071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-102324947/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-572816417/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2236351427/10000000000) := imul_px (-572816417/2500000000) (-2236351427/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-162534007/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-114705477/10000000000) := imul_px (-162534007/10000000000) (-114705477/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-746067327/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-167408017/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4124959777/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5260052957/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (916179/4194304) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1875751/8388608) := rpow_mid 20 (by norm_num) rp130 rp131 h1 h2
  have hx20r : (34082446076213038473/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (10655819697034733059/256000000000000000) := imul_nn (34082446076213038473/819200000000000000) (10655819697034733059/256000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2047571/524288) (2058157/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8019/2048) (5293/524288) (by norm_num) hx20
  have hc20r : (-1444444813/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7080732341/10000000000) := cos_encl2 _ (8019/2048) (isub (-1444444813/2000000000) (-7080732341/10000000000) (imul_py (-715166043/1000000000) (-893911997/1250000000) pt153.1 hd20.1 (by norm_num)) (imul_nx (-14112727/2000000000) (14112727/2000000000) pt153.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-882718283/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3458494759/5000000000) := sin_encl2 _ (8019/2048) (iadd (-882718283/1250000000) (-3458494759/5000000000) (imul_py (-6989545987/10000000000) (-1397837959/2000000000) pt153.2 hd20.1 (by norm_num)) (imul_nx (-72200277/10000000000) (72200277/10000000000) pt153.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1444444813/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7080732341/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-882718283/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3458494759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1614939453/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1546673363/10000000000) := imul_px (-1614939453/10000000000) (-1546673363/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-789527751/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-377726587/2500000000) := imul_px (-789527751/5000000000) (-377726587/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-3107074107/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1881489397/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (101836171/400000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3749146609/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3575033/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3661091/16777216) := rpow_mid 21 (by norm_num) rp133 rp134 h1 h2
  have hx21r : (34637531773968666337/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (67683539443658789/1600000000000000) := imul_nn (34637531773968666337/819200000000000000) (67683539443658789/1600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1201413/262144) (1206779/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9407/2048) (2683/262144) (by norm_num) hx21
  have hc21r : (-258015991/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086771791/10000000000) := cos_encl2 _ (9407/2048) (isub (-258015991/2000000000) (-1086771791/10000000000) (imul_py (-1188456997/10000000000) (-1188394749/10000000000) pt154.1 hd21.1 (by norm_num)) (imul_nx (-50811479/5000000000) (50811479/5000000000) pt154.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9941291011/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1983288729/2000000000) := sin_encl2 _ (9407/2048) (iadd (-9941291011/10000000000) (-1983288729/2000000000) (imul_py (-1241140919/1250000000) (-1241075913/1250000000) pt154.2 hd21.1 (by norm_num)) (imul_nx (-12163659/10000000000) (12163659/10000000000) pt154.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-258015991/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1086771791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9941291011/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1983288729/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-56303741/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-231578649/10000000000) := imul_px (-56303741/2000000000) (-231578649/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1084684463/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-422616163/2000000000) := imul_px (-1084684463/5000000000) (-422616163/2000000000) hp21 hs21 (by norm_num)
  have hS21 : (-847148203/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1056534023/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (376535349/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (818032897/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3491569/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3576917/16777216) := rpow_mid 22 (by norm_num) rp156 rp157 h1 h2
  have hx22r : (35166789991846832621/819200000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (10994838006598720641/256000000000000000) := imul_nn (35166789991846832621/819200000000000000) (10994838006598720641/256000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5483039/1048576) (5504481/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5365/1024) (10721/1048576) (by norm_num) hx22
  have hc22r : (987930431/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (159895953/312500000) := cos_encl2 _ (5365/1024) (isub (987930431/2000000000) (159895953/312500000) (imul_nn (2514014957/5000000000) (5028292737/10000000000) pt155.1 hd22.1 (by norm_num)) (imul_nx (-88377759/10000000000) (88377759/10000000000) pt155.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-8695268469/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8591994691/10000000000) := sin_encl2 _ (5365/1024) (iadd (-8695268469/10000000000) (-8591994691/10000000000) (imul_py (-4321928741/5000000000) (-4321702839/5000000000) pt155.2 hd22.1 (by norm_num)) (imul_px (-51410987/10000000000) (51410987/10000000000) pt155.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (987930431/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (159895953/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-8695268469/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8591994691/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (514004717/5000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1090878587/10000000000) := imul_nn (514004717/5000000000) (1090878587/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-926919389/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-894056031/5000000000) := imul_px (-926919389/5000000000) (-894056031/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1180291689/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-1022189459/10000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1477303429/10000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-38011567/2500000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (853409/4194304) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (1749147/8388608) := rpow_mid 23 (by norm_num) rp159 rp160 h1 h2
  have hx23r : (17836258847307599831/409600000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (11152952926063177179/256000000000000000) := imul_nn (17836258847307599831/409600000000000000) (11152952926063177179/256000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3065217/524288) (3076223/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (11995/2048) (5503/524288) (by norm_num) hx23
  have hc23r : (9061320137/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1829723309/2000000000) := cos_encl2 _ (11995/2048) (isub (9061320137/10000000000) (1829723309/2000000000) (imul_nn (4552358781/5000000000) (113815239/125000000) pt158.1 hd23.1 (by norm_num)) (imul_nx (-1735897/400000000) (1735897/400000000) pt158.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-423017783/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2019405387/5000000000) := sin_encl2 _ (11995/2048) (iadd (-423017783/1000000000) (-2019405387/5000000000) (imul_py (-4134608179/10000000000) (-165375217/400000000) pt158.2 hd23.1 (by norm_num)) (imul_px (-95569651/10000000000) (95569651/10000000000) pt158.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (9061320137/10000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (1829723309/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-423017783/1000000000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-2019405387/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (184369377/1000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (119226241/625000000) := imul_nn (184369377/1000000000) (119226241/625000000) hp23 hc23 (by norm_num)
  have hi23 : (-882053717/10000000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-821771017/10000000000) := imul_px (-882053717/10000000000) (-821771017/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-64611201/1250000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (885430397/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1179678573/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-194763457/2000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have e1 := imul_nx (-442715199/10000000000) (64611201/2500000000) hM hS23 (by norm_num)
  have e2 := imul_px (-8195540399/2500000000) (-3381078873/2500000000) hT hI23 (by norm_num)
  have e3 := icmul (4240495671/1000000000) (2742203543/625000000) (((23:ℕ)):ℝ) (by positivity) hr23 (by norm_num)
  have hPR : (1836015983/2000000000) ≤ PRe 23 σ t ∧ PRe 23 σ t ≤ (15304693/5000000) := iadd (1836015983/2000000000) (15304693/5000000) (iadd (-6644975359/2000000000) (-414558459/312500000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1795484703/2500000000) (12302640321/10000000000) hT hS23 (by norm_num)
  have f2 := imul_nx (239650347/5000000000) (1179678573/10000000000) hM hI23 (by norm_num)
  have f3 := icmul (-20287235491/10000000000) (-18900733391/10000000000) (((23:ℕ)):ℝ) (by positivity) hi23 (by norm_num)
  have hPI : (5269558003/5000000000) ≤ PIm 23 σ t ∧ PIm 23 σ t ≤ (16055287559/5000000000) := isub (5269558003/5000000000) (16055287559/5000000000) (isub (-1672323477/2000000000) (11823339627/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (1/2) ≤ σ ∧ σ ≤ (65/128) := ⟨h1, h2⟩
  have h2s : (0) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-119226241/1250000000) (-907443027/10000000000) hM hr23 (by norm_num)
  have u2 := imul_px (-1531965367/1250000000) (-713294133/625000000) hT hi23 (by norm_num)
  have hY := iadd (-206398951/156250000) (-2464029831/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (25605107447/10000000000) (26505483703/10000000000) hT hr23 (by norm_num)
  have v2 := imul_nx (202232711/5000000000) (441026859/10000000000) hM hi23 (by norm_num)
  have hYI := isub (6291020147/2500000000) (26101018281/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-65/256) (-63/256) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1933119049073/10000000000) (-482802390009/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (0) (542755127/2500000000) hT h2s (by norm_num)
  have g1 := imul_py (-368765628203/10000000000) (-4450698793/125000000) hw hr23 (by norm_num)
  have g2 := imul_px (-191495671/10000000000) (0) hwi hi23 (by norm_num)
  have hZ := iadd (-184478561937/5000000000) (-4450698793/125000000) g1 g2 (by norm_num)
  have g3 := imul_nn (0) (414148183/10000000000) hwi hr23 (by norm_num)
  have g4 := imul_nx (158701204419/10000000000) (21313935533/1250000000) hw hi23 (by norm_num)
  have hZI := isub (-21313935533/1250000000) (-39571764059/2500000000) g3 g4 (by norm_num)
  have hPR2 : (7001676659/5000000000) ≤ PRe2 23 σ t ∧ PRe2 23 σ t ≤ (35924094811/10000000000) := PRe2_encl 23 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-195574273/625000000) ≤ PIm2 23 σ t ∧ PIm2 23 σ t ≤ (9477515499/5000000000) := PIm2_encl 23 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7001676659/5000000000)^2 ≤ PRe2 23 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 23 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 23 σ t (1/2) (65/128) (3557/256) (1749147/8388608) (7001676659/5000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp23.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (56885/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (56885/4096) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3942967736620304209/409600000000000000) := imul_nn (9852740598056104503/1024000000000000000) (3942967736620304209/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1750303/524288) (1752801/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3421/1024) (1249/524288) (by norm_num) hx2
  have hc2r : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898727311/5000000000) := cos_encl2 _ (3421/1024) (isub (-2451728021/2500000000) (-4898727311/5000000000) (imul_py (-9802197261/10000000000) (-1960433889/2000000000) pt75.1 hd2.1 (by norm_num)) (imul_nx (-4714823/10000000000) (4714823/10000000000) pt75.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977883039/5000000000) := sin_encl2 _ (3421/1024) (iadd (-250309353/1250000000) (-977883039/5000000000) (imul_py (-98956163/500000000) (-989558821/5000000000) pt75.2 hd2.1 (by norm_num)) (imul_nx (-5837891/2500000000) (5837891/2500000000) pt75.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4898727311/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-977883039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6897084939/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3426609359/5000000000) := imul_px (-6897084939/10000000000) (-3426609359/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1408316791/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-342009563/2500000000) := imul_px (-1408316791/10000000000) (-342009563/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3102915061/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1573390641/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1408316791/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-342009563/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12498912008187201623/819200000000000000) := imul_nn (15616224377259601681/1024000000000000000) (12498912008187201623/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2814217/1048576) (2821879/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (43/16) (3831/1048576) (by norm_num) hx3
  have hc3r : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8970507963/10000000000) := cos_encl2 _ (43/16) (isub (-4501310059/5000000000) (-8970507963/10000000000) (imul_py (-898659403/1000000000) (-8986534051/10000000000) pt78.1 hd3.1 (by norm_num)) (imul_px (-2003261/1250000000) (2003261/1250000000) pt78.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4419303749/10000000000) := sin_encl2 _ (43/16) (iadd (1088402239/2500000000) (4419303749/10000000000) (imul_nn (2193220857/5000000000) (4386470991/10000000000) pt78.2 hd3.1 (by norm_num)) (imul_nx (-16416379/5000000000) (16416379/5000000000) pt78.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8970507963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4419303749/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5153246549/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5090978703/10000000000) := imul_px (-5153246549/10000000000) (-5090978703/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1235388819/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1264840763/5000000000) := imul_nn (1235388819/5000000000) (1264840763/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-64072859/312500000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1944197421/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1062460847/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (580821637/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (788593547323555703/40960000000000000) := imul_nn (19705481196125428491/1024000000000000000) (788593547323555703/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (412777/1048576) (422807/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (51/128) (5015/1048576) (by norm_num) hx4
  have hc4r : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2308809781/2500000000) := cos_encl2 _ (51/128) (isub (367920887/400000000) (2308809781/2500000000) (imul_nn (9216577943/10000000000) (2304170839/2500000000) pt81.1 hd4.1 (by norm_num)) (imul_px (-2319471/1250000000) (2319471/1250000000) pt81.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (784773503/2000000000) := sin_encl2 _ (51/128) (iadd (1917831153/5000000000) (784773503/2000000000) (imul_nn (3879742723/10000000000) (1939893549/5000000000) pt81.2 hd4.1 (by norm_num)) (imul_px (-44080417/10000000000) (44080417/10000000000) pt81.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2308809781/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (784773503/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4500462431/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4567880263/10000000000) := imul_nn (4500462431/10000000000) (4567880263/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (187673543/1000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1940800529/10000000000) := imul_nn (187673543/1000000000) (1940800529/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2450130943/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1311841421/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2939196277/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3102443803/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1831057512977288123/81920000000000000) := imul_nn (45754710412562504643/2048000000000000000) (1831057512977288123/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3672671/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3581/1024) (5727/1048576) (by norm_num) hx5
  have hc5r : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4677827459/5000000000) := cos_encl2 _ (3581/1024) (isub (-9393812301/10000000000) (-4677827459/5000000000) (imul_py (-9374803523/10000000000) (-585916481/625000000) pt84.1 hd5.1 (by norm_num)) (imul_nx (-9504389/5000000000) (9504389/5000000000) pt84.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3429127799/10000000000) := sin_encl2 _ (3581/1024) (iadd (-706316861/2000000000) (-3429127799/10000000000) (imul_py (-435047751/1250000000) (-217520631/625000000) pt84.2 hd5.1 (by norm_num)) (imul_nx (-51202297/10000000000) (51202297/10000000000) pt84.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4677827459/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3429127799/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1037137547/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2040035157/5000000000) := imul_px (-1037137547/2500000000) (-2040035157/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1559638863/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-747733999/5000000000) := imul_px (-1559638863/10000000000) (-747733999/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-339683849/2000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-91024217/625000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (689778707/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (321395161/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4076969496283541453/163840000000000000) := imul_nn (50937929950657822909/2048000000000000000) (4076969496283541453/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6314887/1048576) (6327417/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6173/1024) (6265/1048576) (by norm_num) hx6
  have hc6r : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9692036691/10000000000) := cos_encl2 _ (6173/1024) (isub (2415434353/2500000000) (9692036691/10000000000) (imul_nn (9676800689/10000000000) (4838486707/5000000000) pt87.1 hd6.1 (by norm_num)) (imul_nx (-15063277/10000000000) (15063277/10000000000) pt87.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463284979/10000000000) := sin_encl2 _ (6173/1024) (iadd (-1289482677/5000000000) (-2463284979/10000000000) (imul_py (-2521147667/10000000000) (-1260551333/5000000000) pt87.2 hd6.1 (by norm_num)) (imul_px (-57817687/10000000000) (57817687/10000000000) pt87.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9692036691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2463284979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3835489907/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (487719673/1250000000) := imul_nn (3835489907/10000000000) (487719673/1250000000) hp6 hc6 (by norm_num)
  have hi6 : (-129777897/1250000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-488934043/5000000000) := imul_px (-129777897/1250000000) (-488934043/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (1068535331/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (305671239/1250000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (170667119/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (629107719/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5534654941453108227/204800000000000000) := imul_nn (55320279627466940591/2048000000000000000) (5534654941453108227/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (992149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1931/1024) (3477/524288) (by norm_num) hx7
  have hc7r : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3034525319/10000000000) := cos_encl2 _ (1931/1024) (isub (-790176617/2500000000) (-3034525319/10000000000) (imul_py (-1548824977/5000000000) (-3097581833/10000000000) pt90.1 hd7.1 (by norm_num)) (imul_px (-31528257/5000000000) (31528257/5000000000) pt90.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4764337331/5000000000) := sin_encl2 _ (1931/1024) (iadd (4743689631/5000000000) (4764337331/5000000000) (imul_nn (594245151/625000000) (2377032877/2500000000) pt90.2 hd7.1 (by norm_num)) (imul_nx (-10271577/5000000000) (10271577/5000000000) pt90.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3034525319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4764337331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-294152823/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-222518911/2000000000) := imul_px (-294152823/2500000000) (-222518911/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (1739251679/5000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3547164633/10000000000) := imul_nn (1739251679/5000000000) (3547164633/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (96045937/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1332775357/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (954959399/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (130508511/312500000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23657806419701631079/819200000000000000) := imul_nn (59116443588389476529/2048000000000000000) (23657806419701631079/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1964395/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7659/2048) (3691/524288) (by norm_num) hx8
  have hc8r : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8223920143/10000000000) := cos_encl2 _ (7659/2048) (isub (-8303412139/10000000000) (-8223920143/10000000000) (imul_py (-4131884267/5000000000) (-2065890937/2500000000) pt93.1 hd8.1 (by norm_num)) (imul_nx (-7928721/2000000000) (7928721/2000000000) pt93.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2786429063/5000000000) := sin_encl2 _ (7659/2048) (iadd (-5689351929/10000000000) (-2786429063/5000000000) (imul_py (-5631174801/10000000000) (-2815517627/5000000000) pt93.2 hd8.1 (by norm_num)) (imul_nx (-7272141/1250000000) (7272141/1250000000) pt93.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8223920143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2786429063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-288839359/1000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-351830063/1250000000) := imul_px (-288839359/1000000000) (-351830063/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-1979076477/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-476828323/2500000000) := imul_px (-1979076477/10000000000) (-476828323/2500000000) hp8 hs8 (by norm_num)
  have hS8 : (-96396711/500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1481865147/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1840761119/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (113447953/500000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (24997824016364311847/819200000000000000) := imul_nn (15616224377266197209/512000000000000000) (24997824016364311847/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5643757/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (43/8) (7661/1048576) (by norm_num) hx9
  have hc9r : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1552343727/2500000000) := cos_encl2 _ (43/8) (isub (3047004901/5000000000) (1552343727/2500000000) (imul_nn (307580513/500000000) (123035489/200000000) pt96.1 hd9.1 (by norm_num)) (imul_nx (-28800229/5000000000) (28800229/5000000000) pt96.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244960341/312500000) := sin_encl2 _ (43/8) (iadd (-7928832277/10000000000) (-244960341/312500000) (imul_py (-1970971701/2500000000) (-1576735277/2000000000) pt96.2 hd9.1 (by norm_num)) (imul_px (-44945473/10000000000) (44945473/10000000000) pt96.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1552343727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-244960341/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (981390103/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1017283077/5000000000) := imul_nn (981390103/5000000000) (1017283077/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-649491053/2500000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-19724423/78125000) := imul_px (-649491053/2500000000) (-19724423/78125000) hp9 hs9 (by norm_num)
  have hS9 : (17422993/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (552701007/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-757203093/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-63941771/2500000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13098255301501704813/409600000000000000) := imul_nn (6546019160870112419/204800000000000000) (13098255301501704813/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (573627/1048576) (589637/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (71/128) (8005/1048576) (by norm_num) hx10
  have hc10r : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8540858119/10000000000) := cos_encl2 _ (71/128) (isub (8460195541/10000000000) (8540858119/10000000000) (imul_nn (4250201487/5000000000) (4250325343/5000000000) pt99.1 hd10.1 (by norm_num)) (imul_px (-40207433/10000000000) (40207433/10000000000) pt99.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5331672159/10000000000) := sin_encl2 _ (71/128) (iadd (650215997/1250000000) (5331672159/10000000000) (imul_nn (5266623329/10000000000) (2633388403/5000000000) pt99.2 hd10.1 (by norm_num)) (imul_px (-64895353/10000000000) (64895353/10000000000) pt99.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8540858119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5331672159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (322600621/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2652706387/10000000000) := imul_nn (322600621/1250000000) (2652706387/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1586800841/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (331192969/2000000000) := imul_nn (1586800841/10000000000) (331192969/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1307825477/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1602703697/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (207399437/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1400197761/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27280854518637215151/819200000000000000) := imul_nn (34084882355179125593/1024000000000000000) (27280854518637215151/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960789/1048576) (1977515/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1923/1024) (8363/1048576) (by norm_num) hx11
  have hc11r : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14735771/50000000) := cos_encl2 _ (1923/1024) (isub (-774824361/2500000000) (-14735771/50000000) (imul_py (-30232739/100000000) (-188948609/625000000) pt102.1 hd11.1 (by norm_num)) (imul_px (-9502943/1250000000) (9502943/1250000000) pt102.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9556153847/10000000000) := sin_encl2 _ (1923/1024) (iadd (2376906491/2500000000) (9556153847/10000000000) (imul_nn (4765869161/5000000000) (9532041489/10000000000) pt102.2 hd11.1 (by norm_num)) (imul_nx (-12056179/5000000000) (12056179/5000000000) pt102.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-14735771/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9556153847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-917130659/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-427961349/5000000000) := imul_px (-917130659/10000000000) (-427961349/5000000000) hp11 hc11 (by norm_num)
  have hi11 : (69030939/250000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (706953901/2500000000) := imul_nn (69030939/250000000) (706953901/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (339704059/2000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (293685587/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (897708827/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (845602673/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28270782954648235661/819200000000000000) := imul_nn (70643411146796414027/2048000000000000000) (28270782954648235661/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227057/1048576) (3244623/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (395/128) (8783/1048576) (by norm_num) hx12
  have hc12r : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2494876731/2500000000) := cos_encl2 _ (395/128) (isub (-1997835171/2000000000) (-2494876731/2500000000) (imul_py (-9984516517/10000000000) (-4992083131/5000000000) pt105.1 hd12.1 (by norm_num)) (imul_px (-2329669/5000000000) (2329669/5000000000) pt105.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (319947893/5000000000) := sin_encl2 _ (395/128) (iadd (472613223/10000000000) (319947893/5000000000) (imul_nn (556244747/10000000000) (278132131/5000000000) pt105.2 hd12.1 (by norm_num)) (imul_nx (-20907881/2500000000) (20907881/2500000000) pt105.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2494876731/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (319947893/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1414093517/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2771124151/10000000000) := imul_px (-1414093517/5000000000) (-2771124151/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (65617967/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (181170599/10000000000) := imul_nn (65617967/5000000000) (181170599/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1129666739/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-84327891/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1861035621/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1102295991/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2918142883985006611/81920000000000000) := imul_nn (72918945283247368971/2048000000000000000) (2918142883985006611/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2196027/524288) (2205125/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2149/512) (4549/524288) (by norm_num) hx13
  have hc13r : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4850730641/10000000000) := cos_encl2 _ (2149/512) (isub (-2500963967/5000000000) (-4850730641/10000000000) (imul_py (-2463211003/5000000000) (-4926236569/10000000000) pt108.1 hd13.1 (by norm_num)) (imul_nx (-9438241/1250000000) (9438241/1250000000) pt108.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8659247779/10000000000) := sin_encl2 _ (2149/512) (iadd (-8745063833/10000000000) (-8659247779/10000000000) (imul_py (-8702319589/10000000000) (-8701992023/10000000000) pt108.2 hd13.1 (by norm_num)) (imul_nx (-10686061/2500000000) (10686061/2500000000) pt108.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4850730641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8659247779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-679881663/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1292497937/10000000000) := imul_px (-679881663/5000000000) (-1292497937/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-9509307/40000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2307293627/10000000000) := imul_px (-9509307/40000000) (-2307293627/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-497886013/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-107133587/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (336186123/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2101890337/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3753069404880370163/102400000000000000) := imul_nn (937822010295068791/25600000000000000) (3753069404880370163/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5489697/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (669/128) (9249/1048576) (by norm_num) hx14
  have hc14r : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497477177/5000000000) := cos_encl2 _ (669/128) (isub (2420581173/5000000000) (2497477177/5000000000) (imul_nn (4917962689/10000000000) (4918154011/10000000000) pt111.1 hd14.1 (by norm_num)) (imul_nx (-76800343/10000000000) (76800343/10000000000) pt111.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8663275499/10000000000) := sin_encl2 _ (669/128) (iadd (-8750375699/10000000000) (-8663275499/10000000000) (imul_py (-1741398991/2000000000) (-8706656243/10000000000) pt111.2 hd14.1 (by norm_num)) (imul_px (-5422593/1250000000) (5422593/1250000000) pt111.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2497477177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8663275499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (248317411/2000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1307716519/10000000000) := imul_nn (248317411/2000000000) (1307716519/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1145456999/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1110912003/5000000000) := imul_px (-1145456999/5000000000) (-1110912003/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-124784301/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-406420873/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-473084753/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-119933669/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120349559132617243/3200000000000000) := imul_nn (76987159167108033259/2048000000000000000) (120349559132617243/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6494549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6333/1024) (9557/1048576) (by norm_num) hx15
  have hc15r : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (249009707/250000000) := cos_encl2 _ (6333/1024) (isub (9942028003/10000000000) (249009707/250000000) (imul_nn (398040059/400000000) (1243926851/1250000000) pt114.1 hd15.1 (by norm_num)) (imul_nx (-280421/312500000) (280421/312500000) pt114.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-893811621/10000000000) := sin_encl2 _ (6333/1024) (iadd (-107525219/1000000000) (-893811621/10000000000) (imul_py (-984552353/10000000000) (-492255729/5000000000) pt114.2 hd15.1 (by norm_num)) (imul_px (-90699837/10000000000) (90699837/10000000000) pt114.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (249009707/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-893811621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (38447909/156250000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2517924293/10000000000) := imul_nn (38447909/156250000) (2517924293/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-67954269/2500000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-27652457/1250000000) := imul_px (-67954269/2500000000) (-27652457/1250000000) hp15 hs15 (by norm_num)
  have hS15 : (606411583/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (105575171/500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-608993291/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-13646133/400000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39410962392264019609/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7885935473233042713/204800000000000000) := imul_nn (39410962392264019609/1024000000000000000) (7885935473233042713/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (826437/1048576) (845755/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1633/2048) (9659/1048576) (by norm_num) hx16
  have hc16r : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3525933807/5000000000) := cos_encl2 _ (1633/2048) (isub (6919751029/10000000000) (3525933807/5000000000) (imul_nn (6985661127/10000000000) (1746489379/2500000000) pt117.1 hd16.1 (by norm_num)) (imul_px (-32955049/5000000000) (32955049/5000000000) pt117.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7219517227/10000000000) := sin_encl2 _ (1633/2048) (iadd (7090510801/10000000000) (7219517227/10000000000) (imul_nn (715486223/1000000000) (3577582899/5000000000) pt117.2 hd16.1 (by norm_num)) (imul_px (-64351429/10000000000) (64351429/10000000000) pt117.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3525933807/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7219517227/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (331318627/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1725191119/10000000000) := imul_nn (331318627/2000000000) (1725191119/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1697473141/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1766205449/10000000000) := imul_nn (1697473141/10000000000) (1766205449/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2869416301/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3836694539/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (479486559/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (356263031/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20136355539536860351/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32233468215337751847/819200000000000000) := imul_nn (20136355539536860351/512000000000000000) (32233468215337751847/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1708867/1048576) (1728701/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3357/2048) (9917/1048576) (by norm_num) hx17
  have hc17r : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294360197/5000000000) := cos_encl2 _ (3357/2048) (isub (-97182609/1250000000) (-294360197/5000000000) (imul_py (-683105909/10000000000) (-683075357/10000000000) pt120.1 hd17.1 (by norm_num)) (imul_px (-94354963/10000000000) (94354963/10000000000) pt120.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983101569/10000000000) := sin_encl2 _ (3357/2048) (iadd (1246216789/1250000000) (9983101569/10000000000) (imul_nn (9976194847/10000000000) (4988320517/5000000000) pt120.2 hd17.1 (by norm_num)) (imul_nx (-1292107/2000000000) (1292107/2000000000) pt120.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-294360197/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9983101569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-184434219/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-68301231/5000000000) := imul_px (-184434219/10000000000) (-68301231/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (2313305721/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2368254917/10000000000) := imul_nn (2313305721/10000000000) (2368254917/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1342491041/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3700092077/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (69819807/250000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3793307041/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10271297338150415387/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1644187974479742581/40960000000000000) := imul_nn (10271297338150415387/256000000000000000) (1644187974479742581/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2540731/1048576) (2560837/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2491/1024) (10053/1048576) (by norm_num) hx18
  have hc18r : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3763762771/5000000000) := cos_encl2 _ (2491/1024) (isub (-1530542339/2000000000) (-3763762771/5000000000) (imul_py (-7590293037/10000000000) (-37949721/50000000) pt123.1 hd18.1 (by norm_num)) (imul_px (-31209329/5000000000) (31209329/5000000000) pt123.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6583334941/10000000000) := sin_encl2 _ (2491/1024) (iadd (6437495077/10000000000) (6583334941/10000000000) (imul_nn (3255132701/5000000000) (813820577/1250000000) pt123.2 hd18.1 (by norm_num)) (imul_nx (-2910813/400000000) (2910813/400000000) pt123.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3763762771/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6583334941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-110218019/625000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1695907191/10000000000) := imul_px (-110218019/625000000) (-1695907191/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (90645609/625000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (303412297/2000000000) := imul_nn (90645609/625000000) (303412297/2000000000) hp18 hs18 (by norm_num)
  have hS18 : (460746889/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1002092443/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (530390253/1250000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2655184263/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (83707455738695971071/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4187360283248347709/102400000000000000) := imul_nn (83707455738695971071/2048000000000000000) (4187360283248347709/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3327829/1048576) (3348651/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (815/256) (10411/1048576) (by norm_num) hx19
  have hc19r : (-624709361/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997303887/2000000000) := cos_encl2 _ (815/256) (isub (-624709361/625000000) (-1997303887/2000000000) (imul_py (-9991180837/10000000000) (-4995344187/5000000000) pt126.1 hd19.1 (by norm_num)) (imul_nx (-4168939/10000000000) (4168939/10000000000) pt126.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-519086957/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-320667317/10000000000) := sin_encl2 _ (815/256) (iadd (-519086957/10000000000) (-320667317/10000000000) (imul_py (-209943743/5000000000) (-104966697/2500000000) pt126.2 hd19.1 (by norm_num)) (imul_nx (-99199471/10000000000) (99199471/10000000000) pt126.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-624709361/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1997303887/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-519086957/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-320667317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-560236253/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-273505799/1250000000) := imul_px (-560236253/2500000000) (-273505799/1250000000) hp19 hc19 (by norm_num)
  have hi19 : (-29094663/2500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-2195569/312500000) := imul_px (-29094663/2500000000) (-2195569/312500000) hp19 hs19 (by norm_num)
  have hS19 : (-659725617/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-91930753/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1031685843/2500000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2620055159/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp73 rp74 h1 h2
  have hx20r : (85165672804839630021/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34082446076233949399/819200000000000000) := imul_nn (85165672804839630021/2048000000000000000) (34082446076233949399/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1018579/262144) (1023789/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (3989/1024) (2605/262144) (by norm_num) hx20
  have hc20r : (-3679082993/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7221764939/10000000000) := cos_encl2 _ (3989/1024) (isub (-3679082993/5000000000) (-7221764939/10000000000) (imul_py (-3645072719/5000000000) (-7289785487/10000000000) pt129.1 hd20.1 (by norm_num)) (imul_nx (-17005137/2500000000) (17005137/2500000000) pt129.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-691742633/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6772199833/10000000000) := sin_encl2 _ (3989/1024) (iadd (-691742633/1000000000) (-6772199833/10000000000) (imul_py (-6844982067/10000000000) (-26736891/39062500) pt129.2 hd20.1 (by norm_num)) (imul_nx (-72444263/10000000000) (72444263/10000000000) pt129.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3679082993/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7221764939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-691742633/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6772199833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-401819131/2500000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1540988661/10000000000) := imul_px (-401819131/2500000000) (-1540988661/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-60440153/400000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-361264983/2500000000) := imul_px (-60440153/400000000) (-361264983/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-1463363879/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-1724850167/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2615739547/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1897525193/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp161 rp162 h1 h2
  have hx21r : (86552728382012412349/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (216484573587434929/5120000000000000) := imul_nn (86552728382012412349/2048000000000000000) (216484573587434929/5120000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (149519/32768) (150193/32768) hx21r (by norm_num)
  have hd21 := dtrig _ (4683/1024) (337/32768) (by norm_num) hx21
  have hc21r : (-297766453/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1285058477/10000000000) := cos_encl2 _ (4683/1024) (isub (-297766453/2000000000) (-1285058477/10000000000) (imul_py (-1386982047/10000000000) (-277381739/2000000000) pt132.1 hd21.1 (by norm_num)) (imul_nx (-50925109/5000000000) (50925109/5000000000) pt132.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4958805631/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888558901/10000000000) := sin_encl2 _ (4683/1024) (iadd (-4958805631/5000000000) (-9888558901/10000000000) (imul_py (-198066939/200000000) (-9902823213/10000000000) pt132.2 hd21.1 (by norm_num)) (imul_nx (-1783039/1250000000) (1783039/1250000000) pt132.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-297766453/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1285058477/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4958805631/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9888558901/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-158626793/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-267394959/10000000000) := imul_px (-158626793/5000000000) (-267394959/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1056666289/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1028805637/5000000000) := imul_px (-1056666289/5000000000) (-1028805637/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-101374417/312500000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-996122563/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (502406969/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (217179889/1250000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (241248433/2500000000) (399161767/2500000000) hM hS21 (by norm_num)
  have e2 := imul_nn (6974085801/10000000000) (24129449191/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (-3331162653/5000000000) (-5615294139/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (1276754227/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (502770053/250000000) := iadd (1276754227/10000000000) (502770053/250000000) (iadd (7939079533/10000000000) (25726096259/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-45052216493/10000000000) (-2765504721/1000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-855145813/10000000000) (-1946827/80000000) hM hI21 (by norm_num)
  have f3 := icmul (-22189992069/5000000000) (-21604918377/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (-399756591/2500000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (17580082741/10000000000) := isub (-399756591/2500000000) (17580082741/10000000000) (isub (-22404431559/5000000000) (-26799901397/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (129519433/10000000000) (624593/40000000) hM hr21 (by norm_num)
  have u2 := imul_px (-3668729361/1250000000) (-5712483487/2000000000) hT hi21 (by norm_num)
  have hY := iadd (-5844063091/2000000000) (-5681253837/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-2202999297/5000000000) (-3711802387/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (49832773/500000000) (1040155879/10000000000) hM hi21 (by norm_num)
  have hYI := isub (-5446154473/10000000000) (-4708457847/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-965643232167/5000000000) (-482344461083/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (2168960571/10000000000) (108499527/250000000) hT h2s (by norm_num)
  have g1 := imul_nx (25795295479/5000000000) (61270755641/10000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-917182341/10000000000) (-111571943/2500000000) hwi hi21 (by norm_num)
  have hZ := iadd (50673408617/10000000000) (60824467869/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-137687457/10000000000) (-3624807/625000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (39699096043/1000000000) (408145060253/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-40828274771/1000000000) (-198524478671/5000000000) g3 g4 (by norm_num)
  have hPR2 : (15680973773/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (136571589/39062500) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-34598683/400000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (9363784439/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15680973773/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 21 σ t (65/128) (33/64) (56885/4096) (1787519/8388608) (15680973773/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (65/128) ≤ σ) (h2 : σ ≤ (33/64)) (h3 : (56885/4096) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56885/4096) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-63/128) ≤ σ - 1 ∧ σ - 1 ≤ (-31/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5867745/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11799217/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (3942967736609951139/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (3942967736609951139/409600000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3505599/1048576) (3510849/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1713/512) (2625/1048576) (by norm_num) hx2
  have hc2r : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9787311787/10000000000) := cos_encl2 _ (1713/512) (isub (-9797491047/10000000000) (-9787311787/10000000000) (imul_py (-244810419/250000000) (-4896193037/5000000000) pt135.1 hd2.1 (by norm_num)) (imul_nx (-5074287/10000000000) (5074287/10000000000) pt135.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2002441127/10000000000) := sin_encl2 _ (1713/512) (iadd (-256434507/1250000000) (-2002441127/10000000000) (imul_py (-253370221/1250000000) (-405391083/2000000000) pt135.2 hd2.1 (by norm_num)) (imul_nx (-1532143/625000000) (1532143/625000000) pt135.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9787311787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2002441127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1378091847/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-684612391/1000000000) := imul_px (-1378091847/2000000000) (-684612391/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-180347347/1250000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-175085871/1250000000) := imul_px (-180347347/1250000000) (-175085871/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (621908153/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (315387609/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-180347347/1250000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-175085871/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9521473/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (300111/524288) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (6249456004083242053/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (6249456004083242053/409600000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2821811/1048576) (2829645/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5519/2048) (3917/1048576) (by norm_num) hx3
  have hc3r : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9002277713/10000000000) := cos_encl2 _ (5519/2048) (isub (-2258654929/2500000000) (-9002277713/10000000000) (imul_py (-9018480177/10000000000) (-2254604313/2500000000) pt136.1 hd3.1 (by norm_num)) (imul_px (-16139539/10000000000) (16139539/10000000000) pt136.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4354223061/10000000000) := sin_encl2 _ (5519/2048) (iadd (857363017/2000000000) (4354223061/10000000000) (imul_nn (540063/1250000) (2160267073/5000000000) pt136.2 hd3.1 (by norm_num)) (imul_nx (-6737783/2000000000) (6737783/2000000000) pt136.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9002277713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4354223061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-129289091/250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5109008799/10000000000) := imul_px (-129289091/250000000) (-5109008799/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (152054407/625000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2492428279/10000000000) := imul_nn (152054407/625000000) (2492428279/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-16496183/80000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1955132709/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (123761467/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1091741311/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8208855/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8298249/16777216) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (7885935473225192583/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (7885935473225192583/409600000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (211325/524288) (216195/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (835/2048) (2435/524288) (by norm_num) hx4
  have hc4r : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (367948349/400000000) := cos_encl2 _ (835/2048) (isub (1145222313/1250000000) (367948349/400000000) (imul_nn (2295048527/2500000000) (9180293121/10000000000) pt137.1 hd4.1 (by norm_num)) (imul_px (-4603901/2500000000) (4603901/2500000000) pt137.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (801552429/2000000000) := sin_encl2 _ (835/2048) (iadd (3922445583/10000000000) (801552429/2000000000) (imul_nn (3965082481/10000000000) (3965125247/10000000000) pt137.2 hd4.1 (by norm_num)) (imul_px (-21318449/5000000000) (21318449/5000000000) pt137.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (367948349/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (801552429/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (896545783/2000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4549811809/10000000000) := imul_nn (896545783/2000000000) (4549811809/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1919197263/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1982296003/10000000000) := imul_nn (1919197263/10000000000) (1982296003/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (60517651/250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (25946791/100000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2909288999/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1537018657/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1829167/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1852313/4194304) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (18310575129752140959/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (18310575129752140959/819200000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3671919/1048576) (3683473/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7183/2048) (5777/1048576) (by norm_num) hx5
  have hc5r : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318778741/10000000000) := cos_encl2 _ (7183/2048) (isub (-9358327121/10000000000) (-9318778741/10000000000) (imul_py (-2334655949/2500000000) (-4669241033/5000000000) pt138.1 hd5.1 (by norm_num)) (imul_nx (-788133/400000000) (788133/400000000) pt138.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-11015067/31250000) := sin_encl2 _ (7183/2048) (iadd (-906943927/2500000000) (-11015067/31250000) (imul_py (-3576325713/10000000000) (-715254287/2000000000) pt138.2 hd5.1 (by norm_num)) (imul_nx (-10289999/2000000000) (10289999/2000000000) pt138.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318778741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-11015067/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-516609877/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-203199417/500000000) := imul_px (-516609877/1250000000) (-203199417/500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1602119471/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1537200703/10000000000) := imul_px (-1602119471/10000000000) (-1537200703/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-107010811/625000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-36732731/250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (163396191/1250000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1536836611/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6660173/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6754063/16777216) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (20384847481396955617/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (20384847481396955617/819200000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3163539/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6185/1024) (3181/524288) (by norm_num) hx6
  have hc6r : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860230201/5000000000) := cos_encl2 _ (6185/1024) (isub (9691066909/10000000000) (4860230201/5000000000) (imul_nn (2426418583/2500000000) (9705852979/10000000000) pt139.1 hd6.1 (by norm_num)) (imul_nx (-14607423/10000000000) (14607423/10000000000) pt139.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-469728543/2000000000) := sin_encl2 _ (6185/1024) (iadd (-308307901/1250000000) (-469728543/2000000000) (imul_py (-2407575119/10000000000) (-601882701/2500000000) pt139.2 hd6.1 (by norm_num)) (imul_px (-58888089/10000000000) (58888089/10000000000) pt139.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860230201/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469728543/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (76942661/200000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1956600009/5000000000) := imul_nn (76942661/200000000) (1956600009/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-992932791/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-233089429/2500000000) := imul_px (-992932791/10000000000) (-233089429/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1067480037/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (1221945389/5000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (314236737/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (120895779/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (768911/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (3122761/8388608) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (22138619765791669883/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (22138619765791669883/819200000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1983841/1048576) (1997471/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (243/128) (6815/1048576) (by norm_num) hx7
  have hc7r : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1578251137/5000000000) := cos_encl2 _ (243/128) (isub (-3279641337/10000000000) (-1578251137/5000000000) (imul_py (-321810579/1000000000) (-3218037821/10000000000) pt140.1 hd7.1 (by norm_num)) (imul_px (-61535547/10000000000) (61535547/10000000000) pt140.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (296529879/312500000) := sin_encl2 _ (243/128) (iadd (2361731337/2500000000) (296529879/312500000) (imul_nn (9467840753/10000000000) (9468040723/10000000000) pt140.2 hd7.1 (by norm_num)) (imul_nx (-4183081/2000000000) (4183081/2000000000) pt140.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1578251137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (296529879/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-610443119/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-1157316837/10000000000) := imul_px (-610443119/5000000000) (-1157316837/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3463671119/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (220773683/625000000) := imul_nn (3463671119/10000000000) (220773683/625000000) hp7 hs7 (by norm_num)
  have hS7 : (228518459/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1286573941/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (236119241/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4136857823/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (2871005/8388608) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5836059/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (23657806419680856677/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (23657806419680856677/819200000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (245525/65536) (246443/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (7687/2048) (459/65536) (by norm_num) hx8
  have hc8r : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8145581999/10000000000) := cos_encl2 _ (7687/2048) (isub (-8226237013/10000000000) (-8145581999/10000000000) (imul_py (-4093004947/5000000000) (-4092904559/5000000000) pt141.1 hd8.1 (by norm_num)) (imul_nx (-40227119/10000000000) (40227119/10000000000) pt141.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5686152289/10000000000) := sin_encl2 _ (7687/2048) (iadd (-725119907/1250000000) (-5686152289/10000000000) (imul_py (-5743626209/10000000000) (-717935667/1250000000) pt141.2 hd8.1 (by norm_num)) (imul_nx (-57333047/10000000000) (57333047/10000000000) pt141.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8145581999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5686152289/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1430773871/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2787829237/10000000000) := imul_px (-1430773871/5000000000) (-2787829237/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-100894989/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-121630517/625000000) := imul_px (-100894989/500000000) (-121630517/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-973736953/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-11728557/78125000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (440002019/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2190769551/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5403665/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5497229/16777216) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (6249456004085881517/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (6249456004085881517/204800000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2821811/524288) (2829645/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5519/1024) (3917/524288) (by norm_num) hx9
  have hc9r : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6324818583/10000000000) := cos_encl2 _ (5519/1024) (isub (3104100203/5000000000) (6324818583/10000000000) (imul_nn (195825689/312500000) (6266596941/10000000000) pt142.1 hd9.1 (by norm_num)) (imul_nx (-29110821/5000000000) (29110821/5000000000) pt142.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3872947271/5000000000) := sin_encl2 _ (5519/1024) (iadd (-1567949717/2000000000) (-3872947271/5000000000) (imul_py (-7792930309/10000000000) (-3896356409/5000000000) pt142.2 hd9.1 (by norm_num)) (imul_px (-11704569/2500000000) (11704569/2500000000) pt142.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6324818583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3872947271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1999559119/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (259049059/1250000000) := imul_nn (1999559119/10000000000) (259049059/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-513755003/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1247412539/5000000000) := imul_px (-513755003/2000000000) (-1247412539/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (52085213/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (71392147/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-808766939/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-304055527/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2558967/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (2605419/8388608) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (2619651060298261247/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (2619651060298261247/81920000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (294769/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1167/2048) (3983/524288) (by norm_num) hx10
  have hc10r : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4230471317/5000000000) := cos_encl2 _ (1167/2048) (isub (4189365389/5000000000) (4230471317/5000000000) (imul_nn (4209857609/5000000000) (4209979097/5000000000) pt143.1 hd10.1 (by norm_num)) (imul_px (-1024611/250000000) (1024611/250000000) pt143.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5458806667/10000000000) := sin_encl2 _ (1167/2048) (iadd (5330718653/10000000000) (5458806667/10000000000) (imul_nn (269734241/500000000) (10789681/20000000) pt143.2 hd10.1 (by norm_num)) (imul_px (-63966167/10000000000) (63966167/10000000000) pt143.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4230471317/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5458806667/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2555953927/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (105115417/400000000) := imul_nn (2555953927/10000000000) (105115417/400000000) hp10 hc10 (by norm_num)
  have hi10 : (1626149787/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1695451571/10000000000) := imul_nn (1626149787/10000000000) (1695451571/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (130401957/500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3199022601/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (12771607/156250000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (347849011/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4872497/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4964641/16777216) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (13640427259308203309/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (13640427259308203309/409600000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1977503/1048576) (1994593/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3879/2048) (8545/1048576) (by norm_num) hx11
  have hc11r : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1549545409/5000000000) := cos_encl2 _ (3879/2048) (isub (-1626869103/5000000000) (-1549545409/5000000000) (imul_py (-3176467249/10000000000) (-127054471/400000000) pt144.1 hd11.1 (by norm_num)) (imul_px (-77270957/10000000000) (77270957/10000000000) pt144.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (475398841/500000000) := sin_encl2 _ (3879/2048) (iadd (4727945487/5000000000) (475398841/500000000) (imul_nn (9481776473/10000000000) (9482091321/10000000000) pt144.2 hd11.1 (by norm_num)) (imul_nx (-25885499/10000000000) (25885499/10000000000) pt144.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1549545409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (475398841/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-9628321/100000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-56253041/625000000) := imul_px (-9628321/100000000) (-56253041/625000000) hp11 hc11 (by norm_num)
  have hi11 : (1373106253/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2813559267/10000000000) := imul_nn (1373106253/5000000000) (2813559267/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (642659/3906250) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (459794789/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1781797677/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4204955311/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2329361/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (1187513/4194304) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (28270782954627415751/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (28270782954627415751/819200000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3244611/1048576) (3261885/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3177/1024) (8637/1048576) (by norm_num) hx12
  have hc12r : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988820099/10000000000) := cos_encl2 _ (3177/1024) (isub (-9995591037/10000000000) (-9988820099/10000000000) (imul_py (-1998475011/2000000000) (-9992036081/10000000000) pt145.1 hd12.1 (by norm_num)) (imul_px (-1607991/5000000000) (1607991/5000000000) pt145.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472742691/10000000000) := sin_encl2 _ (3177/1024) (iadd (61623471/2000000000) (472742691/10000000000) (imul_nn (1952117/50000000) (195218323/5000000000) pt145.2 hd12.1 (by norm_num)) (imul_nx (-16461209/2000000000) (16461209/2000000000) pt145.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9988820099/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (472742691/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2830003333/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2773710247/10000000000) := imul_px (-2830003333/10000000000) (-2773710247/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (1069481/125000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (16730669/1250000000) := imul_nn (1069481/125000000) (16730669/1250000000) hp12 hs12 (by norm_num)
  have hS12 : (-1184796293/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-237368151/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1824576917/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4338800663/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4470361/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2280425/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (29181428839829234823/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (29181428839829234823/819200000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4410165/1048576) (4427979/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8631/2048) (8907/1048576) (by norm_num) hx13
  have hc13r : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-940438223/2000000000) := cos_encl2 _ (8631/2048) (isub (-4851613681/10000000000) (-940438223/2000000000) (imul_py (-4776988569/10000000000) (-4776816227/10000000000) pt146.1 hd13.1 (by norm_num)) (imul_nx (-9328139/1250000000) (9328139/1250000000) pt146.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8744342001/10000000000) := sin_encl2 _ (8631/2048) (iadd (-1765162807/2000000000) (-8744342001/10000000000) (imul_py (-2196309123/2500000000) (-1098114943/1250000000) pt146.2 hd13.1 (by norm_num)) (imul_nx (-40577543/10000000000) (40577543/10000000000) pt146.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-940438223/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8744342001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-16486259/125000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-250583789/2000000000) := imul_px (-16486259/125000000) (-250583789/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2399278519/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1164983673/5000000000) := imul_px (-2399278519/10000000000) (-1164983673/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2503697013/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1727655247/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (249975063/2000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2008833317/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4302763/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4392401/16777216) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (375306940487776483/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (375306940487776483/10240000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5489043/1048576) (5507693/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10739/2048) (9325/1048576) (by norm_num) hx14
  have hc14r : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5142902451/10000000000) := cos_encl2 _ (10739/2048) (isub (2494678371/5000000000) (5142902451/10000000000) (imul_nn (5066029429/10000000000) (1266557441/2500000000) pt147.1 hd14.1 (by norm_num)) (imul_nx (-76672687/10000000000) (76672687/10000000000) pt147.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2144070531/2500000000) := sin_encl2 _ (10739/2048) (iadd (-8666731147/10000000000) (-2144070531/2500000000) (imul_py (-8621677099/10000000000) (-2155334043/2500000000) pt147.2 hd14.1 (by norm_num)) (imul_px (-1407939/312500000) (1407939/312500000) pt147.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5142902451/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2144070531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1279593681/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1346450441/10000000000) := imul_nn (1279593681/10000000000) (1346450441/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-2269015227/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-6873479/31250000) := imul_px (-2269015227/10000000000) (-6873479/31250000) hp14 hs14 (by norm_num)
  have hS14 : (-306025833/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-190602403/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-127392489/1250000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-190679963/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4152385/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (530147/2097152) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (30809487137929160167/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (30809487137929160167/819200000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3246983/524288) (3256441/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6351/1024) (4729/524288) (by norm_num) hx15
  have hc15r : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987242251/5000000000) := cos_encl2 _ (6351/1024) (isub (9959476231/10000000000) (4987242251/5000000000) (imul_nn (9966777639/10000000000) (4983591547/5000000000) pt148.1 hd15.1 (by norm_num)) (imul_nx (-228169/312500000) (228169/312500000) pt148.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-719546599/10000000000) := sin_encl2 _ (6351/1024) (iadd (-899384557/10000000000) (-719546599/10000000000) (imul_py (-809482043/10000000000) (-809449113/10000000000) pt148.2 hd15.1 (by norm_num)) (imul_px (-44951257/5000000000) (44951257/5000000000) pt148.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4987242251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-719546599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1232492319/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (252148773/1000000000) := imul_nn (1232492319/5000000000) (252148773/1000000000) hp15 hc15 (by norm_num)
  have hi15 : (-22735883/1000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-89044407/5000000000) := imul_px (-22735883/1000000000) (-89044407/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (620440653/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (535070731/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-623249371/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-368768777/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (4016477/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (4104431/16777216) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (15771870946455652717/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2465524521252521133/64000000000000000) := imul_nn (15771870946455652717/409600000000000000) (2465524521252521133/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (845301/1048576) (864779/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (835/1024) (9739/1048576) (by norm_num) hx16
  have hc16r : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6923173669/10000000000) := cos_encl2 _ (835/1024) (isub (1696910837/2500000000) (6923173669/10000000000) (imul_nn (6855260661/10000000000) (1713889089/2500000000) pt149.1 hd16.1 (by norm_num)) (imul_px (-67617313/10000000000) (67617313/10000000000) pt149.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835968919/2500000000) := sin_encl2 _ (835/1024) (iadd (7216215123/10000000000) (1835968919/2500000000) (imul_nn (3639944197/5000000000) (1456040481/2000000000) pt149.2 hd16.1 (by norm_num)) (imul_px (-63673271/10000000000) (63673271/10000000000) pt149.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6923173669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1835968919/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (324993293/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1693707027/10000000000) := imul_nn (324993293/2000000000) (1693707027/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (863783421/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (449157223/2500000000) := imul_nn (863783421/5000000000) (449157223/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (2865847771/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3833989951/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (4810681/100000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (285572023/2000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3892865/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1989999/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (8058367053829218763/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (10077739864811143827/256000000000000000) := imul_nn (8058367053829218763/204800000000000000) (10077739864811143827/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1728433/1048576) (1748047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3395/2048) (9807/1048576) (by norm_num) hx17
  have hc17r : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774879417/10000000000) := cos_encl2 _ (3395/2048) (isub (-240316233/2500000000) (-774879417/10000000000) (imul_py (-868091159/10000000000) (-86805319/1000000000) pt150.1 hd17.1 (by norm_num)) (imul_px (-93173773/10000000000) (93173773/10000000000) pt150.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246296077/1250000000) := sin_encl2 _ (3395/2048) (iadd (1244211867/1250000000) (1246296077/1250000000) (imul_nn (9961813919/10000000000) (9962249633/10000000000) pt150.2 hd17.1 (by norm_num)) (imul_nx (-8118983/10000000000) (8118983/10000000000) pt150.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-774879417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1246296077/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-57009347/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-44949367/2500000000) := imul_px (-57009347/2500000000) (-44949367/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (2309584059/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (94609373/400000000) := imul_nn (2309584059/10000000000) (94609373/400000000) hp17 hs17 (by norm_num)
  have hS17 : (2637810383/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3654192483/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2790652159/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (94827361/250000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (118119/524288) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (483267/2097152) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (4110469936196745431/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (514052617141992121/12800000000000000) := imul_nn (4110469936196745431/102400000000000000) (514052617141992121/12800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2560689/1048576) (2580815/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5021/2048) (10063/1048576) (by norm_num) hx18
  have hc18r : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-306058091/400000000) := cos_encl2 _ (5021/2048) (isub (-7773972173/10000000000) (-306058091/400000000) (imul_py (-1928222453/2500000000) (-1928133659/2500000000) pt151.1 hd18.1 (by norm_num)) (imul_px (-61082361/10000000000) (61082361/10000000000) pt151.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6438870449/10000000000) := sin_encl2 _ (5021/2048) (iadd (1258107769/2000000000) (6438870449/10000000000) (imul_nn (6364558097/10000000000) (6364851197/10000000000) pt151.2 hd18.1 (by norm_num)) (imul_nx (-18504813/2500000000) (18504813/2500000000) pt151.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-306058091/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6438870449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-223928941/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-861913577/5000000000) := imul_px (-223928941/1250000000) (-861913577/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (141722137/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (5795981/39062500) := imul_nn (141722137/1000000000) (5795981/39062500) hp18 hs18 (by norm_num)
  have hS18 : (169275771/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1930365329/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4207873529/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (659608197/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (229743/1048576) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3761431/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (33498882265965882123/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1309171181112276769/32000000000000000) := imul_nn (33498882265965882123/819200000000000000) (1309171181112276769/32000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1673935/524288) (1684273/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6559/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4987437071/5000000000) := cos_encl2 _ (6559/2048) (isub (-4993694273/5000000000) (-4987437071/5000000000) (imul_py (-1247671737/1250000000) (-1247611099/1250000000) pt152.1 hd19.1 (by norm_num)) (imul_nx (-120293/200000000) (120293/200000000) pt152.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102324947/2000000000) := sin_encl2 _ (6559/2048) (iadd (-44279301/625000000) (-102324947/2000000000) (imul_py (-610061601/10000000000) (-12200639/200000000) pt152.2 hd19.1 (by norm_num)) (imul_nx (-19681443/2000000000) (19681443/2000000000) pt152.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4987437071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-102324947/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1119580057/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2185494909/10000000000) := imul_px (-1119580057/5000000000) (-2185494909/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-15883783/1000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-56048489/5000000000) := imul_px (-15883783/1000000000) (-56048489/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1392781259/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-12756479/500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4049035699/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2582384299/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (1789971/8388608) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3664721/16777216) := rpow_mid 20 (by norm_num) rp73 rp74 h1 h2
  have hx20r : (34082446076213038473/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (10655819697034733059/256000000000000000) := imul_nn (34082446076213038473/819200000000000000) (10655819697034733059/256000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2047571/524288) (2058157/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8019/2048) (5293/524288) (by norm_num) hx20
  have hc20r : (-1444444813/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7080732341/10000000000) := cos_encl2 _ (8019/2048) (isub (-1444444813/2000000000) (-7080732341/10000000000) (imul_py (-715166043/1000000000) (-893911997/1250000000) pt153.1 hd20.1 (by norm_num)) (imul_nx (-14112727/2000000000) (14112727/2000000000) pt153.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-882718283/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3458494759/5000000000) := sin_encl2 _ (8019/2048) (iadd (-882718283/1250000000) (-3458494759/5000000000) (imul_py (-6989545987/10000000000) (-1397837959/2000000000) pt153.2 hd20.1 (by norm_num)) (imul_nx (-72200277/10000000000) (72200277/10000000000) pt153.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1444444813/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7080732341/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-882718283/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3458494759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1577582133/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-18886187/125000000) := imul_px (-1577582133/10000000000) (-18886187/125000000) hp20 hc20 (by norm_num)
  have hi20 : (-771264131/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-368988831/2500000000) := imul_px (-771264131/5000000000) (-368988831/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-5801491/19531250) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-88301227/500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2506507437/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (1844406637/5000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3491003/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (1787519/8388608) := rpow_mid 21 (by norm_num) rp161 rp162 h1 h2
  have hx21r : (34637531773968666337/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (67683539443658789/1600000000000000) := imul_nn (34637531773968666337/819200000000000000) (67683539443658789/1600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1201413/262144) (1206779/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9407/2048) (2683/262144) (by norm_num) hx21
  have hc21r : (-258015991/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086771791/10000000000) := cos_encl2 _ (9407/2048) (isub (-258015991/2000000000) (-1086771791/10000000000) (imul_py (-1188456997/10000000000) (-1188394749/10000000000) pt154.1 hd21.1 (by norm_num)) (imul_nx (-50811479/5000000000) (50811479/5000000000) pt154.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9941291011/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1983288729/2000000000) := sin_encl2 _ (9407/2048) (iadd (-9941291011/10000000000) (-1983288729/2000000000) (imul_py (-1241140919/1250000000) (-1241075913/1250000000) pt154.2 hd21.1 (by norm_num)) (imul_nx (-12163659/10000000000) (12163659/10000000000) pt154.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-258015991/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1086771791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9941291011/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1983288729/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-3436271/125000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-226135467/10000000000) := imul_px (-3436271/125000000) (-226135467/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2118378469/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-2063413531/10000000000) := imul_px (-2118378469/10000000000) (-2063413531/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-202829067/625000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1992160007/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (48516121/1250000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1625399743/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3408261/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1745787/8388608) := rpow_mid 22 (by norm_num) rp163 rp164 h1 h2
  have hx22r : (35166789991846832621/819200000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (10994838006598720641/256000000000000000) := imul_nn (35166789991846832621/819200000000000000) (10994838006598720641/256000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (5483039/1048576) (5504481/1048576) hx22r (by norm_num)
  have hd22 := dtrig _ (5365/1024) (10721/1048576) (by norm_num) hx22
  have hc22r : (987930431/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (159895953/312500000) := cos_encl2 _ (5365/1024) (isub (987930431/2000000000) (159895953/312500000) (imul_nn (2514014957/5000000000) (5028292737/10000000000) pt155.1 hd22.1 (by norm_num)) (imul_nx (-88377759/10000000000) (88377759/10000000000) pt155.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-8695268469/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8591994691/10000000000) := sin_encl2 _ (5365/1024) (iadd (-8695268469/10000000000) (-8591994691/10000000000) (imul_py (-4321928741/5000000000) (-4321702839/5000000000) pt155.2 hd22.1 (by norm_num)) (imul_px (-51410987/10000000000) (51410987/10000000000) pt155.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (987930431/2000000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (159895953/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-8695268469/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8591994691/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (8027851/80000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (1064850907/10000000000) := imul_nn (8027851/80000000) (1064850907/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-904803673/5000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1745448137/10000000000) := imul_px (-904803673/5000000000) (-1745448137/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-2241783697/10000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-9273091/100000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-710739189/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (-60024197/5000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have e1 := imul_nx (89833069/2000000000) (551688957/5000000000) hM hS22 (by norm_num)
  have e2 := imul_px (-3950155149/2000000000) (-1667224827/10000000000) hT hI22 (by norm_num)
  have e3 := icmul (88306361/40000000) (11713359977/5000000000) (((22:ℕ)):ℝ) (by positivity) hr22 (by norm_num)
  have hPR : (55499597/200000000) ≤ PRe 22 σ t ∧ PRe 22 σ t ≤ (22862873041/10000000000) := iadd (55499597/200000000) (22862873041/10000000000) (iadd (-24127013/12500000) (-563846913/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-15574266817/5000000000) (-2575682527/2000000000) hT hS22 (by norm_num)
  have f2 := imul_nx (1453711/250000000) (69963389/1000000000) hM hI22 (by norm_num)
  have f3 := icmul (-9952840403/2500000000) (-19199929507/5000000000) (((22:ℕ)):ℝ) (by positivity) hi22 (by norm_num)
  have hPI : (655169149/1000000000) ≤ PIm 22 σ t ∧ PIm 22 σ t ≤ (26874800537/10000000000) := isub (655169149/1000000000) (26874800537/10000000000) (isub (-7962041881/2500000000) (-517462443/400000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (65/128) ≤ σ ∧ σ ≤ (33/64) := ⟨h1, h2⟩
  have h2s : (1/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-262053153/5000000000) (-486061291/10000000000) hM hr22 (by norm_num)
  have u2 := imul_px (-1257182291/500000000) (-4848135609/2000000000) hT hi22 (by norm_num)
  have hY := iadd (-12833876063/5000000000) (-3090842417/1250000000) u1 u2 (by norm_num)
  have v1 := imul_nn (6968144289/5000000000) (3698901051/2500000000) hT hr22 (by norm_num)
  have v2 := imul_nx (845451441/10000000000) (222666529/2500000000) hM hi22 (by norm_num)
  have hYI := isub (6522811231/5000000000) (13950152763/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2537841797/10000000000) (-614929199/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-193311782837/1000000000) (-482802084833/2500000000) hm hsq (by norm_num)
  have hwi := imul_nn (2169990539/10000000000) (542755127/1250000000) hT h2s (by norm_num)
  have g1 := imul_py (-25731028411/1250000000) (-24224144997/1250000000) hw hr22 (by norm_num)
  have g2 := imul_px (-196434733/2500000000) (-189380297/5000000000) hwi hi22 (by norm_num)
  have hZ := iadd (-10331698311/500000000) (-19417192057/1000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (54438627/2500000000) (57795329/1250000000) hwi hr22 (by norm_num)
  have g4 := imul_nx (84270599951/2500000000) (349818422291/10000000000) hw hi22 (by norm_num)
  have hZI := isub (-349600667783/10000000000) (-84155009293/2500000000) g3 g4 (by norm_num)
  have hPR2 : (143556451/100000000) ≤ PRe2 22 σ t ∧ PRe2 22 σ t ≤ (6992249881/2000000000) := PRe2_encl 22 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-873814923/5000000000) ≤ PIm2 22 σ t ∧ PIm2 22 σ t ≤ (74519193/39062500) := PIm2_encl 22 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (143556451/100000000)^2 ≤ PRe2 22 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 22 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 22 σ t (65/128) (33/64) (3557/256) (1745787/8388608) (143556451/100000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp22.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (56831/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (56831/4096) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp165 rp166 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19696123709226378527/2048000000000000000) := imul_nn (4921691555559278907/512000000000000000) (19696123709226378527/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (872683/262144) (874005/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6823/2048) (661/262144) (by norm_num) hx2
  have hc2r : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815344079/10000000000) := cos_encl2 _ (6823/2048) (isub (-9824897049/10000000000) (-9815344079/10000000000) (imul_py (-4910068087/5000000000) (-4910052477/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-38087/80000000) (38087/80000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1863333417/10000000000) := sin_encl2 _ (6823/2048) (iadd (-1912862661/10000000000) (-1863333417/10000000000) (imul_py (-1888101041/10000000000) (-1888095037/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-1238081/500000000) (1238081/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9815344079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1863333417/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6872417343/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6828652953/10000000000) := imul_px (-6872417343/10000000000) (-6828652953/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-334507081/2500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1296343473/10000000000) := imul_px (-334507081/2500000000) (-1296343473/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3127582657/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3171347047/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-334507081/2500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1296343473/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp167 rp168 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62435234977347882169/4096000000000000000) := imul_nn (7800696555681297389/512000000000000000) (62435234977347882169/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2798747/1048576) (2806629/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2737/1024) (3941/1048576) (by norm_num) hx3
  have hc3r : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2226083753/2500000000) := cos_encl2 _ (2737/1024) (isub (-446917823/500000000) (-2226083753/2500000000) (imul_py (-4460688621/5000000000) (-892131423/1000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8489609/5000000000) (8489609/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4551165613/10000000000) := sin_encl2 _ (2737/1024) (iadd (89681459/200000000) (4551165613/10000000000) (imul_nn (4517603327/10000000000) (1129408809/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-33530377/10000000000) (33530377/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2226083753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4551165613/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-2536367309/5000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1252559153/2500000000) := imul_px (-2536367309/5000000000) (-1252559153/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (504614133/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2582897143/10000000000) := imul_nn (504614133/2000000000) (2582897143/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1945151961/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-367777913/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1185042341/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (128655367/1000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp169 rp170 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3939224741842752409/204800000000000000) := imul_nn (9843383111125161279/512000000000000000) (3939224741842752409/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (394053/1048576) (403643/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (779/2048) (4795/1048576) (by norm_num) hx4
  have hc4r : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9302246717/10000000000) := cos_encl2 _ (779/2048) (isub (9268194707/10000000000) (9302246717/10000000000) (imul_nn (928517217/1000000000) (4642634627/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16977463/10000000000) (16977463/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (375511097/1000000000) := sin_encl2 _ (779/2048) (iadd (3670151523/10000000000) (375511097/1000000000) (imul_nn (3712611837/10000000000) (116020333/312500000) pt6.2 hd4.1 (by norm_num)) (imul_px (-21230157/5000000000) (21230157/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9302246717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (375511097/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4485947911/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2275730401/5000000000) := imul_nn (4485947911/10000000000) (2275730401/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (888204719/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1837323919/10000000000) := imul_nn (888204719/5000000000) (1837323919/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (50815919/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2712571237/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2961451779/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3123877589/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp171 rp172 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9146596600159291669/409600000000000000) := imul_nn (22855627794463404567/1024000000000000000) (9146596600159291669/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (909683/262144) (912525/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3559/1024) (1421/262144) (by norm_num) hx5
  have hc5r : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714749643/5000000000) := cos_encl2 _ (3559/1024) (isub (-4732589039/5000000000) (-4714749643/5000000000) (imul_py (-9447408083/10000000000) (-9447269281/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-3553999/2000000000) (3553999/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1613461459/5000000000) := sin_encl2 _ (3559/1024) (iadd (-1664696963/5000000000) (-1613461459/5000000000) (imul_py (-409772813/1250000000) (-163906717/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-25605711/5000000000) (25605711/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714749643/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1613461459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-1031959249/2500000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4060891389/10000000000) := imul_px (-1031959249/2500000000) (-4060891389/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-181496789/1250000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1389700883/10000000000) := imul_px (-181496789/1250000000) (-1389700883/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-793520523/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-168540019/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1509477467/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (867088353/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp173 rp174 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20365496479150034659/819200000000000000) := imul_nn (25444776222494345321/1024000000000000000) (20365496479150034659/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (393931/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6149/1024) (395/65536) (by norm_num) hx6
  have hc6r : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9631789903/10000000000) := cos_encl2 _ (6149/1024) (isub (9598498821/10000000000) (9631789903/10000000000) (imul_nn (9615057037/10000000000) (9615231687/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2069777/1250000000) (2069777/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268923551/1000000000) := sin_encl2 _ (6149/1024) (iadd (-1402595839/5000000000) (-268923551/1000000000) (imul_py (-549447709/2000000000) (-2747188643/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-57953133/10000000000) (57953133/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9631789903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-268923551/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (939354659/2500000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3823604299/10000000000) := imul_nn (939354659/2500000000) (3823604299/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1113598103/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1052725411/10000000000) := imul_px (-1113598103/10000000000) (-1052725411/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (217037759/1000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2475284147/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (98969841/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (136290259/2000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp175 rp176 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27647004920253282381/1024000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (27647004920253282381/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (971733/524288) (978475/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3809/2048) (3371/524288) (by norm_num) hx7
  have hc7r : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2788892163/10000000000) := cos_encl2 _ (3809/2048) (isub (-116488369/400000000) (-2788892163/10000000000) (imul_py (-712645039/2500000000) (-178157577/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-61629069/10000000000) (61629069/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4801715473/5000000000) := sin_encl2 _ (3809/2048) (iadd (9566576223/10000000000) (4801715473/5000000000) (imul_nn (239622613/250000000) (9585102649/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-18328297/10000000000) (18328297/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2788892163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4801715473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1067748799/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-125888343/1250000000) := imul_px (-1067748799/10000000000) (-125888343/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (863655071/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (352105603/1000000000) := imul_nn (863655071/2500000000) (352105603/1000000000) hp7 hs7 (by norm_num)
  have hS7 : (1102628791/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1468177403/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (60164057/156250000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (168100293/400000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp177 rp178 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118176742255257396137/4096000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (118176742255257396137/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3884785/1048576) (3899663/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3801/1024) (7439/1048576) (by norm_num) hx8
  have hc8r : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2094690077/2500000000) := cos_encl2 _ (3801/1024) (isub (-8455577653/10000000000) (-2094690077/2500000000) (imul_py (-2104318723/2500000000) (-8417063069/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-38302761/10000000000) (38302761/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5339174911/10000000000) := sin_encl2 _ (3801/1024) (iadd (-682342691/1250000000) (-5339174911/10000000000) (imul_py (-2699513077/5000000000) (-1079778057/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-29857687/5000000000) (29857687/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2094690077/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5339174911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-578785583/2000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1410712217/5000000000) := imul_px (-578785583/2000000000) (-1410712217/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1868258461/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1797888709/10000000000) := imul_px (-1868258461/10000000000) (-1797888709/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-447824781/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1353247031/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1982241187/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (300577327/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp179 rp180 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124870469954645355241/4096000000000000000) := imul_nn (7800696555684592021/256000000000000000) (124870469954645355241/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399515/262144) (1403429/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10949/2048) (1957/262144) (by norm_num) hx9
  have hc9r : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (747785509/1250000000) := cos_encl2 _ (10949/2048) (isub (2930905013/5000000000) (747785509/1250000000) (imul_nn (740245567/1250000000) (2961064781/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-6015451/1000000000) (6015451/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8013379547/10000000000) := sin_encl2 _ (10949/2048) (iadd (-506376611/625000000) (-8013379547/10000000000) (imul_py (-8057814931/10000000000) (-1007198799/1250000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-8842169/2000000000) (8842169/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (747785509/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8013379547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (185586003/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (481699243/2500000000) := imul_nn (185586003/1000000000) (481699243/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-5219063/20000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2537050969/10000000000) := imul_px (-5219063/20000000) (-2537050969/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (32280453/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (573549941/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-627290313/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-132432353/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp181 rp182 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65429106709997660739/2048000000000000000) := imul_nn (3269901090559515511/102400000000000000) (65429106709997660739/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (135449/262144) (139495/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (537/1024) (2023/262144) (by norm_num) hx10
  have hc10r : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (543425929/625000000) := cos_encl2 _ (537/1024) (isub (8617276831/10000000000) (543425929/625000000) (imul_nn (8655916969/10000000000) (4328087363/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-19320069/5000000000) (19320069/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2536929889/5000000000) := sin_encl2 _ (537/1024) (iadd (988021797/2000000000) (2536929889/5000000000) (imul_nn (5006909833/10000000000) (500705893/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-4175053/625000000) (4175053/625000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (543425929/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2536929889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2581857913/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2652378803/10000000000) := imul_nn (2581857913/10000000000) (2652378803/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (740063231/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1547795823/10000000000) := imul_nn (740063231/5000000000) (1547795823/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2646418819/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (403241093/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (852836149/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (141536347/1000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp183 rp184 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136274786248454915553/4096000000000000000) := imul_nn (17026255384498180117/512000000000000000) (136274786248454915553/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (963689/524288) (972183/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3781/2048) (4247/524288) (by norm_num) hx11
  have hc11r : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1320614817/5000000000) := cos_encl2 _ (3781/2048) (isub (-349653019/1250000000) (-1320614817/5000000000) (imul_py (-1359635751/5000000000) (-679795571/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-1559053/200000000) (1559053/200000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4822602943/5000000000) := sin_encl2 _ (3781/2048) (iadd (600052199/625000000) (4822602943/5000000000) (imul_nn (962286267/1000000000) (12028973/12500000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11013743/5000000000) (11013743/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1320614817/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4822602943/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-812380331/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-30113547/400000000) := imul_px (-812380331/10000000000) (-30113547/400000000) hp11 hc11 (by norm_num)
  have hi11 : (2736558741/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (350149609/1250000000) := imul_nn (2736558741/10000000000) (350149609/1250000000) hp11 hs11 (by norm_num)
  have hS11 : (229254811/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2473090069/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (358939489/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2108280171/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp185 rp186 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141219729814152578083/4096000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (141219729814152578083/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (99775/32768) (100321/32768) hx12r (by norm_num)
  have hd12 := dtrig _ (6253/2048) (273/32768) (by norm_num) hx12
  have hc12r : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1244160079/1250000000) := cos_encl2 _ (6253/2048) (isub (-1246041489/1250000000) (-1244160079/1250000000) (imul_py (-4980489561/5000000000) (-4980316711/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-735279/1000000000) (735279/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30173067/312500000) := sin_encl2 _ (6253/2048) (iadd (31981269/400000000) (30173067/312500000) (imul_nn (882519619/10000000000) (3530201/40000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-41493947/5000000000) (41493947/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1244160079/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30173067/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2768024029/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1355351867/5000000000) := imul_px (-2768024029/10000000000) (-1355351867/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (217746661/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (268112339/10000000000) := imul_nn (217746661/10000000000) (268112339/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-933985541/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-47522733/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3807141551/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4484672681/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp187 rp188 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14576863693394735933/409600000000000000) := imul_nn (36424845825297966399/1024000000000000000) (14576863693394735933/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (544607/131072) (546849/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (8527/2048) (1121/131072) (by norm_num) hx13
  have hc13r : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-642950981/1250000000) := cos_encl2 _ (8527/2048) (isub (-5289729703/10000000000) (-642950981/1250000000) (imul_py (-5216764173/10000000000) (-2608286689/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-7296553/1000000000) (7296553/1000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697301131/2000000000) := sin_encl2 _ (8527/2048) (iadd (-1715210193/2000000000) (-1697301131/2000000000) (imul_py (-8531434321/10000000000) (-8531122299/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11154161/2500000000) (11154161/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-642950981/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1697301131/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1409472693/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-83959131/625000000) := imul_px (-1409472693/10000000000) (-83959131/625000000) hp13 hc13 (by norm_num)
  have hi13 : (-2285128037/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-27705053/125000000) := imul_px (-2285128037/10000000000) (-27705053/125000000) hp13 hs13 (by norm_num)
  have hS13 : (-1171729117/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1580959761/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (761006757/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2268268441/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp189 rp190 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18747533387426941789/512000000000000000) := imul_nn (468465664223161979/12800000000000000) (18747533387426941789/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1358679/262144) (1363369/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10633/2048) (2345/262144) (by norm_num) hx14
  have hc14r : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (469277169/1000000000) := cos_encl2 _ (10633/2048) (isub (4533854629/10000000000) (469277169/1000000000) (imul_nn (2306610433/5000000000) (4613405453/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-79366237/10000000000) (79366237/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2207651841/2500000000) := sin_encl2 _ (10633/2048) (iadd (-1782700093/2000000000) (-2207651841/2500000000) (imul_py (-8872231407/10000000000) (-4435938211/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-20634529/5000000000) (20634529/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (469277169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2207651841/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1139045169/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (150441437/1250000000) := imul_nn (1139045169/10000000000) (150441437/1250000000) hp14 hc14 (by norm_num)
  have hi14 : (-91440021/400000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-88740919/400000000) := imul_px (-91440021/400000000) (-88740919/400000000) hp14 hs14 (by norm_num)
  have hS14 : (-240882613/2000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-75485653/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-763987011/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (24872733/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp191 rp192 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (601176566323791029/16000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (601176566323791029/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6457233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12593/2048) (9617/1048576) (by norm_num) hx15
  have hc15r : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480570959/2500000000) := cos_encl2 _ (12593/2048) (isub (9897313771/10000000000) (2480570959/2500000000) (imul_nn (1981918081/2000000000) (4955003601/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-6138317/5000000000) (6138317/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2436757/19531250) := sin_encl2 _ (12593/2048) (iadd (-1429454867/10000000000) (-2436757/19531250) (imul_py (-10708523/80000000) (-334627269/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-22722373/2500000000) (22722373/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2480570959/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2436757/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2398318263/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (98231297/400000000) := imul_nn (2398318263/10000000000) (98231297/400000000) hp15 hc15 (by norm_num)
  have hi15 : (-176896277/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-302323327/10000000000) := imul_px (-176896277/5000000000) (-302323327/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (596952599/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (25979427/125000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-223555913/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-252577861/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp193 rp194 h1 h2
  have hx16r : (19686766222256897621/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39392247418414964439/1024000000000000000) := imul_nn (19686766222256897621/512000000000000000) (39392247418414964439/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (394053/524288) (403643/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (779/1024) (4795/524288) (by norm_num) hx16
  have hc16r : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1826575287/2500000000) := cos_encl2 _ (779/1024) (isub (448742873/625000000) (1826575287/2500000000) (imul_nn (7242942093/10000000000) (7243245023/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-504449/80000000) (504449/80000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (435052313/625000000) := sin_encl2 _ (779/1024) (iadd (1365611807/2000000000) (435052313/625000000) (imul_nn (6894303847/10000000000) (1723648049/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-16561203/2500000000) (16561203/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1826575287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (435052313/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1682037709/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (437283919/2500000000) := imul_nn (1682037709/10000000000) (437283919/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (99975933/625000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (833215611/5000000000) := imul_nn (99975933/625000000) (833215611/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (2875942907/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (956872459/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (481835363/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1413853361/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp195 rp196 h1 h2
  have hx17r : (10058615674732243619/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161014347556109675241/4096000000000000000) := imul_nn (10058615674732243619/256000000000000000) (161014347556109675241/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (834711/524288) (844649/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (205/128) (4969/524288) (by norm_num) hx17
  have hc17r : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-212868079/10000000000) := cos_encl2 _ (205/128) (isub (-804689/20000000) (-212868079/10000000000) (imul_py (-153806599/5000000000) (-307599381/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-47365651/5000000000) (47365651/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998183027/10000000000) := sin_encl2 _ (205/128) (iadd (9757718/9765625) (9998183027/10000000000) (imul_nn (624676167/625000000) (9995267587/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-36443/125000000) (36443/125000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-212868079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9998183027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-11669657/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-24155559/5000000000) := imul_px (-11669657/1250000000) (-24155559/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (283461961/1250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1159954869/5000000000) := imul_nn (283461961/1250000000) (1159954869/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (2782585651/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1889589359/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2749531051/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3733763099/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp197 rp198 h1 h2
  have hx18r : (5130771166733759503/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8213135868652390843/204800000000000000) := imul_nn (5130771166733759503/128000000000000000) (8213135868652390843/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (156301/65536) (157555/65536) hx18r (by norm_num)
  have hd18 := dtrig _ (613/256) (627/65536) (by norm_num) hx18
  have hc18r : (-925236981/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7271543731/10000000000) := cos_encl2 _ (613/256) (isub (-925236981/1250000000) (-7271543731/10000000000) (imul_py (-7336887681/10000000000) (-3668275949/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-65008167/10000000000) (65008167/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6724351923/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (429065671/625000000) := sin_encl2 _ (613/256) (iadd (6724351923/10000000000) (429065671/625000000) (imul_nn (6794545841/10000000000) (3397428409/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-35096959/5000000000) (35096959/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-925236981/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7271543731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6724351923/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (429065671/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1667605767/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1601657269/10000000000) := imul_px (-1667605767/10000000000) (-1601657269/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (740565383/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (386664391/2500000000) := imul_nn (740565383/5000000000) (386664391/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (278744971/2500000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2177521449/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4230661817/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5280420663/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp199 rp200 h1 h2
  have hx19r : (41813977943129251299/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20916926453132359027/512000000000000000) := imul_nn (41813977943129251299/1024000000000000000) (20916926453132359027/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1643535/524288) (1653745/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (805/256) (5105/524288) (by norm_num) hx19
  have hc19r : (-2500060739/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999839329/2000000000) := cos_encl2 _ (805/256) (isub (-2500060739/2500000000) (-1999839329/2000000000) (imul_py (-1249994603/1250000000) (-9999482777/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-71533/2500000000) (71533/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2535113/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (67985201/10000000000) := sin_encl2 _ (805/256) (iadd (-2535113/200000000) (67985201/10000000000) (imul_py (-14692961/5000000000) (-29384527/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-760701/78125000) (760701/78125000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2500060739/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1999839329/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2535113/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (67985201/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2191056197/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2141002661/10000000000) := imul_px (-2191056197/10000000000) (-2141002661/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-27772201/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (7447789/5000000000) := imul_px (-27772201/10000000000) (7447789/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1076076313/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (9129697/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (262680601/625000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5295316241/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-4422197/2500000000) (104244893/2000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (58286362731/10000000000) (73471220043/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-41630067743/10000000000) (-40679050559/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (83193031/50000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (33313393949/10000000000) := iadd (83193031/50000000) (33313393949/10000000000) (iadd (58268673943/10000000000) (18498111127/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-14930296129/10000000000) (126672317/2500000000) hT hS19 (by norm_num)
  have f2 := imul_py (-512983761/2000000000) (-1001469791/5000000000) hM hI19 (by norm_num)
  have f3 := icmul (-527671819/10000000000) (141507991/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-13210372529/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (899819973/2500000000) := isub (-13210372529/10000000000) (899819973/2500000000) (isub (-12927356547/10000000000) (3071608073/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (51016079/500000000) (530646423/5000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-385332509/10000000000) (206672509/10000000000) hT hi19 (by norm_num)
  have hY := iadd (634989071/10000000000) (253593071/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1900023113/625000000) (-185573601/62500000) hT hr19 (by norm_num)
  have v2 := imul_nx (-3607523/5000000000) (21019/15625000) hM hi19 (by norm_num)
  have hYI := isub (-1900863873/625000000) (-14842280557/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-481905975491/2500000000) (-962858510017/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4333801269/10000000000) (650379181/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (206148263211/5000000000) (422353229589/10000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-9031231/5000000000) (4843887/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (10306961599/250000000) (422362917363/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-285003467/2000000000) (-231967001/2500000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (-2871307219/10000000000) (2676717923/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-6778453181/10000000000) (388687843/2000000000) g3 g4 (by norm_num)
  have hPR2 : (17812862399/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (696967367/200000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (160217797/1000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (18814714733/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (17812862399/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (160217797/1000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (33/64) (67/128) (56831/4096) (3675893/16777216) (17812862399/10000000000) (160217797/1000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (56831/4096) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56831/4096) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp165 rp166 h1 h2
  have hx2r : (19696123709174662317/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (19696123709174662317/2048000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3496017/1048576) (3500975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6833/2048) (2479/1048576) (by norm_num) hx2
  have hc2r : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1961239081/2000000000) := cos_encl2 _ (6833/2048) (isub (-490768849/500000000) (-1961239081/2000000000) (imul_py (-4905399951/5000000000) (-9810772483/10000000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-2288539/5000000000) (2288539/5000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956414263/5000000000) := sin_encl2 _ (6833/2048) (iadd (-979611257/5000000000) (-956414263/5000000000) (imul_py (-968014113/5000000000) (-968011407/5000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-1449643/625000000) (1449643/625000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1961239081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-956414263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-137315163/200000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6822288111/10000000000) := imul_px (-137315163/200000000) (-6822288111/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-685228289/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-166347227/1250000000) := imul_px (-685228289/5000000000) (-166347227/1250000000) hp2 hs2 (by norm_num)
  have hS2 : (62684837/200000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3177711889/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-685228289/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-166347227/1250000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp167 rp168 h1 h2
  have hx3r : (31217617488622196459/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (31217617488622196459/2048000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1403257/524288) (1407111/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5489/2048) (1927/524288) (by norm_num) hx3
  have hc3r : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8937801537/10000000000) := cos_encl2 _ (5489/2048) (isub (-1121323699/1250000000) (-8937801537/10000000000) (imul_py (-4477112903/5000000000) (-8954165323/10000000000) pt55.1 hd3.1 (by norm_num)) (imul_px (-8181893/5000000000) (8181893/5000000000) pt55.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4485083437/10000000000) := sin_encl2 _ (5489/2048) (iadd (4419231549/10000000000) (4485083437/10000000000) (imul_nn (556517807/1250000000) (445217253/1000000000) pt55.2 hd3.1 (by norm_num)) (imul_nx (-32910907/10000000000) (32910907/10000000000) pt55.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8937801537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4485083437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-636378463/1250000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-5029067351/10000000000) := imul_px (-636378463/1250000000) (-5029067351/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (2486586103/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2545393901/10000000000) := imul_nn (2486586103/10000000000) (2545393901/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-978392927/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-925677731/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (44645181/400000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (242923217/2000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp169 rp170 h1 h2
  have hx4r : (39392247418375751049/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (39392247418375751049/2048000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (100909/262144) (103379/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (399/1024) (1235/262144) (by norm_num) hx4
  have hc4r : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4634161279/5000000000) := cos_encl2 _ (399/1024) (isub (4616214019/5000000000) (4634161279/5000000000) (imul_nn (9250323969/10000000000) (9250426627/10000000000) pt56.1 hd4.1 (by norm_num)) (imul_px (-17895931/10000000000) (17895931/10000000000) pt56.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3842212441/10000000000) := sin_encl2 _ (399/1024) (iadd (234688123/625000000) (3842212441/10000000000) (imul_nn (1899295063/5000000000) (3798632283/10000000000) pt56.2 hd4.1 (by norm_num)) (imul_px (-21790079/5000000000) (21790079/5000000000) pt56.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4634161279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3842212441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (558579537/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (226743109/500000000) := imul_nn (558579537/1250000000) (226743109/500000000) hp4 hc4 (by norm_num)
  have hi4 : (1817482223/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (375988293/2000000000) := imul_nn (1817482223/10000000000) (375988293/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (1255925221/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (1341753359/5000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (733402937/2500000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (61891151/200000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp171 rp172 h1 h2
  have hx5r : (91465966001489313777/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (91465966001489313777/4096000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3650093/1048576) (3661267/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1785/512) (5587/1048576) (by norm_num) hx5
  have hc5r : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9393508769/10000000000) := cos_encl2 _ (1785/512) (isub (-4714827641/5000000000) (-9393508769/10000000000) (imul_py (-1176456103/1250000000) (-9411515227/10000000000) pt57.1 hd5.1 (by norm_num)) (imul_nx (-9003229/5000000000) (9003229/5000000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832320581/2500000000) := sin_encl2 _ (1785/512) (iadd (-1714812093/5000000000) (-832320581/2500000000) (imul_py (-3379477241/10000000000) (-3379429269/10000000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-10029389/2000000000) (10029389/2000000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9393508769/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-832320581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4112345231/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4045391777/10000000000) := imul_px (-4112345231/10000000000) (-4045391777/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1495685499/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1433782803/10000000000) := imul_px (-1495685499/10000000000) (-1433782803/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1600494789/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1361885059/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1437926249/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1660774747/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp173 rp174 h1 h2
  have hx6r : (101827482395646513551/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (101827482395646513551/4096000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6302641/1048576) (6315087/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6161/1024) (6223/1048576) (by norm_num) hx6
  have hc6r : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9662399193/10000000000) := cos_encl2 _ (6161/1024) (isub (2407740197/2500000000) (9662399193/10000000000) (imul_nn (1205824381/1250000000) (9646764933/10000000000) pt58.1 hd6.1 (by norm_num)) (imul_nx (-781713/500000000) (781713/500000000) pt58.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1288538397/5000000000) := sin_encl2 _ (6161/1024) (iadd (-672906199/2500000000) (-1288538397/5000000000) (imul_py (-329296749/1250000000) (-1317163799/5000000000) pt58.2 hd6.1 (by norm_num)) (imul_px (-14312701/2500000000) (14312701/2500000000) pt58.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9662399193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1288538397/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (754025233/2000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (7671511/20000000) := imul_nn (754025233/2000000000) (7671511/20000000) hp6 hc6 (by norm_num)
  have hi6 : (-1068514601/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-504409937/5000000000) := imul_px (-1068514601/10000000000) (-504409937/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (135601961/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2473870441/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (5772057/156250000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (651954873/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp175 rp176 h1 h2
  have hx7r : (110588019680909412949/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (110588019680909412949/4096000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (61145/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (3835/2048) (215/32768) (by norm_num) hx7
  have hc7r : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1454660523/5000000000) := cos_encl2 _ (3835/2048) (isub (-3034681077/10000000000) (-1454660523/5000000000) (imul_py (-2972033049/10000000000) (-1485984537/5000000000) pt59.1 hd7.1 (by norm_num)) (imul_px (-15662007/2500000000) (15662007/2500000000) pt59.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (597977659/625000000) := sin_encl2 _ (3835/2048) (iadd (9528436339/10000000000) (597977659/625000000) (imul_nn (4773968339/5000000000) (1909628441/2000000000) pt59.2 hd7.1 (by norm_num)) (imul_nx (-19500339/10000000000) (19500339/10000000000) pt59.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1454660523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (597977659/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-139081571/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-525297623/5000000000) := imul_px (-139081571/1250000000) (-525297623/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (688169491/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3507934369/10000000000) := imul_nn (688169491/2000000000) (3507934369/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (132122351/1250000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (284655039/2000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3810259103/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2079944621/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp177 rp178 h1 h2
  have hx8r : (118176742255153622731/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (118176742255153622731/4096000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3899653/1048576) (3914491/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7631/2048) (7419/1048576) (by norm_num) hx8
  have hc8r : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300734551/10000000000) := cos_encl2 _ (7631/2048) (isub (-2094755441/2500000000) (-8300734551/10000000000) (imul_py (-8339982533/10000000000) (-4169886891/5000000000) pt60.1 hd8.1 (by norm_num)) (imul_nx (-39039231/10000000000) (39039231/10000000000) pt60.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5458524759/10000000000) := sin_encl2 _ (7631/2048) (iadd (-1394169697/2500000000) (-5458524759/10000000000) (imul_py (-1379417707/2500000000) (-5517532719/10000000000) pt60.2 hd8.1 (by norm_num)) (imul_nx (-1475199/250000000) (1475199/250000000) pt60.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300734551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5458524759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-716931651/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2795150407/10000000000) := imul_px (-716931651/2500000000) (-2795150407/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-954311289/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-28719969/156250000) := imul_px (-954311289/5000000000) (-28719969/156250000) hp8 hs8 (by norm_num)
  have hS8 : (-452686949/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-342968803/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (76065461/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1160905613/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp179 rp180 h1 h2
  have hx9r : (31217617488635381251/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (31217617488635381251/1024000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1403257/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5489/1024) (1927/262144) (by norm_num) hx9
  have hc9r : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (380890123/625000000) := cos_encl2 _ (5489/1024) (isub (597685887/1000000000) (380890123/625000000) (imul_nn (6035468883/10000000000) (1207126391/2000000000) pt61.1 hd9.1 (by norm_num)) (imul_nx (-58610013/10000000000) (58610013/10000000000) pt61.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7928568753/10000000000) := sin_encl2 _ (5489/1024) (iadd (-8017519089/10000000000) (-7928568753/10000000000) (imul_py (-7973151631/10000000000) (-7972936211/10000000000) pt61.2 hd9.1 (by norm_num)) (imul_px (-22183729/5000000000) (22183729/5000000000) pt61.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (380890123/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7928568753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1892284709/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2453571/12500000) := imul_nn (1892284709/10000000000) (2453571/12500000) hp9 hc9 (by norm_num)
  have hi9 : (-1291156631/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2510199713/10000000000) := imul_px (-1291156631/5000000000) (-2510199713/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (81536913/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (147745397/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-680676737/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-188388487/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp181 rp182 h1 h2
  have hx10r : (13085821341989143441/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (13085821341989143441/409600000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (34857/65536) (35863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1105/2048) (503/65536) (by norm_num) hx10
  have hc10r : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (269338337/312500000) := cos_encl2 _ (1105/2048) (isub (2134927901/2500000000) (269338337/312500000) (imul_nn (2144785711/2500000000) (1072424443/1250000000) pt62.1 hd10.1 (by norm_num)) (imul_px (-985781/250000000) (985781/250000000) pt62.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601677369/5000000000) := sin_encl2 _ (1105/2048) (iadd (126787669/250000000) (2601677369/5000000000) (imul_nn (321084693/625000000) (513750641/1000000000) pt62.2 hd10.1 (by norm_num)) (imul_px (-8231041/1250000000) (8231041/1250000000) pt62.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (269338337/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2601677369/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (102344731/400000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (164324901/625000000) := imul_nn (102344731/400000000) (164324901/625000000) hp10 hc10 (by norm_num)
  have hi10 : (1519495093/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1587298641/10000000000) := imul_nn (1519495093/10000000000) (1587298641/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (660038797/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (805045001/2500000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (209704589/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (699455077/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp183 rp184 h1 h2
  have hx11r : (68137393124175485827/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (68137393124175485827/2048000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1944355/1048576) (1961181/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1907/1024) (8413/1048576) (by norm_num) hx11
  have hc11r : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2797032539/10000000000) := cos_encl2 _ (1907/1024) (isub (-2950820491/10000000000) (-2797032539/10000000000) (imul_py (-2873972767/10000000000) (-2873880263/10000000000) pt63.1 hd11.1 (by norm_num)) (imul_px (-19211931/2500000000) (19211931/2500000000) pt63.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9601173303/10000000000) := sin_encl2 _ (1907/1024) (iadd (9554747743/10000000000) (9601173303/10000000000) (imul_nn (478890319/500000000) (4789057333/5000000000) pt63.2 hd11.1 (by norm_num)) (imul_nx (-23058637/10000000000) (23058637/10000000000) pt63.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2797032539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9601173303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-214247089/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-199311927/2500000000) := imul_px (-214247089/2500000000) (-199311927/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2723422281/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (697102191/2500000000) := imul_nn (2723422281/10000000000) (697102191/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (111447927/625000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (302866537/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3562240637/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2093659459/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp185 rp186 h1 h2
  have hx12r : (141219729814048577353/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (141219729814048577353/4096000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (802565/262144) (806907/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (6287/2048) (2171/262144) (by norm_num) hx12
  have hc12r : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9967976907/10000000000) := cos_encl2 _ (6287/2048) (isub (-9980196063/10000000000) (-9967976907/10000000000) (imul_py (-9974257511/10000000000) (-9973915459/10000000000) pt64.1 hd12.1 (by norm_num)) (imul_px (-742319/1250000000) (742319/1250000000) pt64.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (99959037/1250000000) := sin_encl2 _ (6287/2048) (iadd (158609983/2500000000) (99959037/1250000000) (imul_nn (358521909/5000000000) (71706841/1000000000) pt64.2 hd12.1 (by norm_num)) (imul_nx (-41301943/5000000000) (41301943/5000000000) pt64.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9967976907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (99959037/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-346414811/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2714706157/10000000000) := imul_px (-346414811/1250000000) (-2714706157/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (17278511/1000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (222054417/10000000000) := imul_nn (17278511/1000000000) (222054417/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-123518957/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-291773861/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3735025747/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (881874667/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp187 rp188 h1 h2
  have hx13r : (145768636933843301769/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (145768636933843301769/4096000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1093695/262144) (1098177/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4281/1024) (2241/262144) (by norm_num) hx13
  have hc13r : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-15613559/31250000) := cos_encl2 _ (4281/1024) (isub (-5143893047/10000000000) (-15613559/31250000) (imul_py (-2535104299/5000000000) (-5070023329/10000000000) pt65.1 hd13.1 (by norm_num)) (imul_nx (-73684449/10000000000) (73684449/10000000000) pt65.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1715135801/2000000000) := sin_encl2 _ (4281/1024) (iadd (-8662681717/10000000000) (-1715135801/2000000000) (imul_py (-8619337839/10000000000) (-8619022883/10000000000) pt65.2 hd13.1 (by norm_num)) (imul_nx (-21671939/5000000000) (21671939/5000000000) pt65.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-15613559/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1715135801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1370613849/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-260976829/2000000000) := imul_px (-1370613849/10000000000) (-260976829/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2308211197/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2239693471/10000000000) := imul_px (-2308211197/10000000000) (-2239693471/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-471753101/2000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-798329003/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (28536291/200000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (271209983/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp189 rp190 h1 h2
  have hx14r : (1874753338741392749/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (1874753338741392749/51200000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2726411/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2667/512) (4597/524288) (by norm_num) hx14
  have hc14r : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2420719631/5000000000) := cos_encl2 _ (2667/512) (isub (4687076467/10000000000) (2420719631/5000000000) (imul_nn (2382083147/5000000000) (952869887/2000000000) pt66.1 hd14.1 (by norm_num)) (imul_nx (-77089827/10000000000) (77089827/10000000000) pt66.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749985103/10000000000) := sin_encl2 _ (2667/512) (iadd (-8833871479/10000000000) (-8749985103/10000000000) (imul_py (-4396048637/5000000000) (-2197939827/2500000000) pt66.2 hd14.1 (by norm_num)) (imul_px (-8354841/2000000000) (8354841/2000000000) pt66.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2420719631/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749985103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (147192407/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (620829759/5000000000) := imul_nn (147192407/1250000000) (620829759/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-28319731/125000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2198268157/10000000000) := imul_px (-28319731/125000000) (-2198268157/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1181226249/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-44374811/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-83876393/1000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-28588293/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp191 rp192 h1 h2
  have hx15r : (153901200978786332201/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (153901200978786332201/4096000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3228325/524288) (3237723/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12629/2048) (4699/524288) (by norm_num) hx15
  have hc15r : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9942438461/10000000000) := cos_encl2 _ (12629/2048) (isub (396846861/400000000) (9942438461/10000000000) (imul_nn (310362673/312500000) (198640089/200000000) pt67.1 hd15.1 (by norm_num)) (imul_nx (-10434011/10000000000) (10434011/10000000000) pt67.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-21502091/200000000) := sin_encl2 _ (12629/2048) (iadd (-626592549/5000000000) (-21502091/200000000) (imul_py (-291042051/2500000000) (-291030361/2500000000) pt67.2 hd15.1 (by norm_num)) (imul_px (-44508447/5000000000) (44508447/5000000000) pt67.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9942438461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-21502091/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2404099477/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2460770729/10000000000) := imul_nn (2404099477/10000000000) (2460770729/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-310165481/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-260519463/10000000000) := imul_px (-310165481/10000000000) (-260519463/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (305718307/2500000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2105772241/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1148929411/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-72276939/2500000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp193 rp194 h1 h2
  have hx16r : (78784494836777814851/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19705481196145044501/512000000000000000) := imul_nn (78784494836777814851/2048000000000000000) (19705481196145044501/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (403415/524288) (413225/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1595/2048) (4905/524288) (by norm_num) hx16
  have hc16r : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (448951599/625000000) := cos_encl2 _ (1595/2048) (isub (3525740713/5000000000) (448951599/625000000) (imul_nn (3558598881/5000000000) (55605541/78125000) pt68.1 hd16.1 (by norm_num)) (imul_px (-4107271/625000000) (4107271/625000000) pt68.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3545453757/5000000000) := sin_encl2 _ (1595/2048) (iadd (1739355937/2500000000) (3545453757/5000000000) (imul_nn (7024011927/10000000000) (1404863867/2000000000) pt68.2 hd16.1 (by norm_num)) (imul_px (-66588179/10000000000) (66588179/10000000000) pt68.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (448951599/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3545453757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (103247267/625000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (343934253/2000000000) := imul_nn (103247267/625000000) (343934253/2000000000) hp16 hc16 (by norm_num)
  have hi16 : (203740163/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1697570229/10000000000) := imul_nn (203740163/1250000000) (1697570229/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (5749659/20000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1912721753/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (480991893/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1408462473/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp195 rp196 h1 h2
  have hx17r : (40253586889001347589/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80545422158199608619/2048000000000000000) := imul_nn (40253586889001347589/1024000000000000000) (80545422158199608619/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (422321/262144) (427343/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (3319/2048) (2511/262144) (by norm_num) hx17
  have hc17r : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80438879/2000000000) := cos_encl2 _ (3319/2048) (isub (-593553741/10000000000) (-80438879/2000000000) (imul_py (-497885489/10000000000) (-497862647/10000000000) pt69.1 hd17.1 (by norm_num)) (imul_px (-23917063/2500000000) (23917063/2500000000) pt69.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992366911/10000000000) := sin_encl2 _ (3319/2048) (iadd (9982370523/10000000000) (9992366911/10000000000) (imul_nn (4993569811/5000000000) (2496899453/2500000000) pt69.2 hd17.1 (by norm_num)) (imul_nx (-4769099/10000000000) (4769099/10000000000) pt69.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-80438879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9992366911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-27544827/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-22819839/2500000000) := imul_px (-27544827/2000000000) (-22819839/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (141595763/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (1159280103/5000000000) := imul_nn (141595763/625000000) (1159280103/5000000000) hp17 hs17 (by norm_num)
  have hS17 : (547421073/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (74683283/200000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2746524101/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3727022679/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp197 rp198 h1 h2
  have hx18r : (20532839671617934393/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4108518935262775937/102400000000000000) := imul_nn (20532839671617934393/512000000000000000) (4108518935262775937/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2520773/1048576) (2540859/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4943/2048) (10043/1048576) (by norm_num) hx18
  have hc18r : (-1505734681/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1480174377/2000000000) := cos_encl2 _ (4943/2048) (isub (-1505734681/2000000000) (-1480174377/2000000000) (imul_py (-3732471921/5000000000) (-933075181/1250000000) pt70.1 hd18.1 (by norm_num)) (imul_px (-63729563/10000000000) (63729563/10000000000) pt70.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3291057291/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3362707263/5000000000) := sin_encl2 _ (4943/2048) (iadd (3291057291/5000000000) (3362707263/5000000000) (imul_nn (6653611957/10000000000) (6653917151/10000000000) pt70.2 hd18.1 (by norm_num)) (imul_nx (-571979/80000000) (571979/80000000) pt70.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1505734681/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1480174377/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3291057291/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3362707263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-848084021/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1630143569/10000000000) := imul_px (-848084021/5000000000) (-1630143569/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (18122513/125000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (757599153/5000000000) := imul_nn (18122513/125000000) (757599153/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (1040937323/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2104020581/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4196325141/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1048444197/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp199 rp200 h1 h2
  have hx19r : (167335411624954473669/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10463431967343524393/256000000000000000) := imul_nn (167335411624954473669/4096000000000000000) (10463431967343524393/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3307477/1048576) (3328043/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (405/128) (10283/1048576) (by norm_num) hx19
  have hc19r : (-9999678987/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9994791557/10000000000) := cos_encl2 _ (405/128) (isub (-9999678987/10000000000) (-9994791557/10000000000) (imul_py (-9997475637/10000000000) (-9996994907/10000000000) pt71.1 hd19.1 (by norm_num)) (imul_nx (-44067/200000000) (44067/200000000) pt71.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-80680283/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-126627177/10000000000) := sin_encl2 _ (405/128) (iadd (-80680283/2500000000) (-126627177/10000000000) (imul_py (-224679557/10000000000) (-14041797/625000000) pt71.2 hd19.1 (by norm_num)) (imul_nx (-3921663/400000000) (3921663/400000000) pt71.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9999678987/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9994791557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-80680283/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-126627177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2190932631/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-428011891/2000000000) := imul_px (-2190932631/10000000000) (-428011891/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-8838537/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-2711309/1000000000) := imul_px (-8838537/1250000000) (-2711309/1000000000) hp19 hs19 (by norm_num)
  have hS19 : (-287498827/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-18019437/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (825123369/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1043021579/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (686991/400000000) (278514489/5000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (57241926493/10000000000) (18098181439/2500000000) hT hI19 (by norm_num)
  have e3 := icmul (-41627719989/10000000000) (-8132225929/2000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (15631381279/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (32288625089/10000000000) := iadd (15631381279/10000000000) (32288625089/10000000000) (iadd (14314775317/2500000000) (36474877367/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-7981742337/5000000000) (-250015289/5000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-2526067887/10000000000) (-1966114277/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-167932203/1250000000) (-51514871/1000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-13482221687/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (3369494933/10000000000) := isub (-13482221687/10000000000) (3369494933/10000000000) (isub (-13997370397/10000000000) (2026037309/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (254968021/2500000000) (530616497/5000000000) hM hr19 (by norm_num)
  have u2 := imul_px (-981526439/10000000000) (-23511719/625000000) hT hi19 (by norm_num)
  have hY := iadd (7669129/2000000000) (68504549/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-30413097543/10000000000) (-14846401231/5000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (12921081/10000000000) (34249331/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-15223673437/5000000000) (-29705723543/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-241181690991/1250000000) (-963772888481/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2167930603/5000000000) (3253440857/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (412506256493/10000000000) (211365134717/5000000000) hw hr19 (by norm_num)
  have g2 := imul_px (-11502263/2500000000) (-11755859/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (412460247441/10000000000) (16908740543/400000000) g1 g2 (by norm_num)
  have g3 := imul_px (-356403487/2500000000) (-231975019/2500000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (1306543053/2500000000) (6821418559/5000000000) hw hi19 (by norm_num)
  have hZI := isub (-7534225533/5000000000) (-192314759/312500000) g3 g4 (by norm_num)
  have hPR2 : (8548947353/5000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (8530870209/2500000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (652275193/5000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (742647073/400000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (8548947353/5000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (652275193/5000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (33/64) (67/128) (28429/2048) (3675893/16777216) (8548947353/5000000000) (652275193/5000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (14201/1024) ≤ t) (h4 : t ≤ (56831/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (14201/1024) ≤ t ∧ t ≤ (56831/4096) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp201 rp202 h1 h2
  have hx2r : (4921691555559278907/512000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (19696123709226378527/2048000000000000000) := imul_nn (4921691555559278907/512000000000000000) (19696123709226378527/2048000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (872683/262144) (874005/262144) hx2r (by norm_num)
  have hd2 := dtrig _ (6823/2048) (661/262144) (by norm_num) hx2
  have hc2r : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9815344079/10000000000) := cos_encl2 _ (6823/2048) (isub (-9824897049/10000000000) (-9815344079/10000000000) (imul_py (-4910068087/5000000000) (-4910052477/5000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-38087/80000000) (38087/80000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1863333417/10000000000) := sin_encl2 _ (6823/2048) (iadd (-1912862661/10000000000) (-1863333417/10000000000) (imul_py (-1888101041/10000000000) (-1888095037/10000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-1238081/500000000) (1238081/500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9824897049/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9815344079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1912862661/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1863333417/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3417650999/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3395887183/5000000000) := imul_px (-3417650999/5000000000) (-3395887183/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-266160427/2000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-644671243/5000000000) := imul_px (-266160427/2000000000) (-644671243/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (1582349001/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1604112817/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-266160427/2000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-644671243/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp203 rp204 h1 h2
  have hx3r : (7800696555681297389/512000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (62435234977347882169/4096000000000000000) := imul_nn (7800696555681297389/512000000000000000) (62435234977347882169/4096000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2798747/1048576) (2806629/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (2737/1024) (3941/1048576) (by norm_num) hx3
  have hc3r : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2226083753/2500000000) := cos_encl2 _ (2737/1024) (isub (-446917823/500000000) (-2226083753/2500000000) (imul_py (-4460688621/5000000000) (-892131423/1000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-8489609/5000000000) (8489609/5000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4551165613/10000000000) := sin_encl2 _ (2737/1024) (iadd (89681459/200000000) (4551165613/10000000000) (imul_nn (4517603327/10000000000) (1129408809/2500000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-33530377/10000000000) (33530377/10000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-446917823/500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-2226083753/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (89681459/200000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4551165613/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-314336391/625000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4967418123/10000000000) := imul_px (-314336391/625000000) (-4967418123/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (625376999/2500000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2560823311/10000000000) := imul_nn (625376999/2500000000) (2560823311/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-932342127/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1759192489/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1170705861/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (50859233/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp205 rp206 h1 h2
  have hx4r : (9843383111125161279/512000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (3939224741842752409/204800000000000000) := imul_nn (9843383111125161279/512000000000000000) (3939224741842752409/204800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (394053/1048576) (403643/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (779/2048) (4795/1048576) (by norm_num) hx4
  have hc4r : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9302246717/10000000000) := cos_encl2 _ (779/2048) (isub (9268194707/10000000000) (9302246717/10000000000) (imul_nn (928517217/1000000000) (4642634627/5000000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-16977463/10000000000) (16977463/10000000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (375511097/1000000000) := sin_encl2 _ (779/2048) (iadd (3670151523/10000000000) (375511097/1000000000) (imul_nn (3712611837/10000000000) (116020333/312500000) pt6.2 hd4.1 (by norm_num)) (imul_px (-21230157/5000000000) (21230157/5000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9268194707/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9302246717/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3670151523/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (375511097/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (277351589/625000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2251216189/5000000000) := imul_nn (277351589/625000000) (2251216189/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (1757274013/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (181753223/1000000000) := imul_nn (1757274013/10000000000) (181753223/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (257294117/1000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2743239889/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1463989937/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (617802611/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp207 rp208 h1 h2
  have hx5r : (22855627794463404567/1024000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (9146596600159291669/409600000000000000) := imul_nn (22855627794463404567/1024000000000000000) (9146596600159291669/409600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (909683/262144) (912525/262144) hx5r (by norm_num)
  have hd5 := dtrig _ (3559/1024) (1421/262144) (by norm_num) hx5
  have hc5r : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4714749643/5000000000) := cos_encl2 _ (3559/1024) (isub (-4732589039/5000000000) (-4714749643/5000000000) (imul_py (-9447408083/10000000000) (-9447269281/10000000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-3553999/2000000000) (3553999/2000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1613461459/5000000000) := sin_encl2 _ (3559/1024) (iadd (-1664696963/5000000000) (-1613461459/5000000000) (imul_py (-409772813/1250000000) (-163906717/500000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-25605711/5000000000) (25605711/5000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4732589039/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4714749643/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1664696963/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-1613461459/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-509532447/1250000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-2005075121/5000000000) := imul_px (-509532447/1250000000) (-2005075121/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1433831859/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-274467293/2000000000) := imul_px (-1433831859/10000000000) (-274467293/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-751659203/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1266910353/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (298829603/2000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (171667659/1000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp209 rp210 h1 h2
  have hx6r : (25444776222494345321/1024000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (20365496479150034659/819200000000000000) := imul_nn (25444776222494345321/1024000000000000000) (20365496479150034659/819200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (393141/65536) (393931/65536) hx6r (by norm_num)
  have hd6 := dtrig _ (6149/1024) (395/65536) (by norm_num) hx6
  have hc6r : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9631789903/10000000000) := cos_encl2 _ (6149/1024) (isub (9598498821/10000000000) (9631789903/10000000000) (imul_nn (9615057037/10000000000) (9615231687/10000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-2069777/1250000000) (2069777/1250000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-268923551/1000000000) := sin_encl2 _ (6149/1024) (iadd (-1402595839/5000000000) (-268923551/1000000000) (imul_py (-549447709/2000000000) (-2747188643/10000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-57953133/10000000000) (57953133/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9598498821/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9631789903/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1402595839/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-268923551/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3705188531/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3770453601/10000000000) := imul_nn (3705188531/10000000000) (3770453601/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-274529583/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-259522993/2500000000) := imul_px (-274529583/2500000000) (-259522993/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (17614961/80000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (156471453/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (396029683/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (339292309/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp211 rp212 h1 h2
  have hx7r : (27633870026721236179/1024000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (27647004920253282381/1024000000000000000) := imul_nn (27633870026721236179/1024000000000000000) (27647004920253282381/1024000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (971733/524288) (978475/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (3809/2048) (3371/524288) (by norm_num) hx7
  have hc7r : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2788892163/10000000000) := cos_encl2 _ (3809/2048) (isub (-116488369/400000000) (-2788892163/10000000000) (imul_py (-712645039/2500000000) (-178157577/625000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-61629069/10000000000) (61629069/10000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4801715473/5000000000) := sin_encl2 _ (3809/2048) (iadd (9566576223/10000000000) (4801715473/5000000000) (imul_nn (239622613/250000000) (9585102649/10000000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-18328297/10000000000) (18328297/10000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-116488369/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-2788892163/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9566576223/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4801715473/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-42065563/400000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-495956037/5000000000) := imul_px (-42065563/400000000) (-495956037/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3402498881/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3467931887/10000000000) := imul_nn (3402498881/10000000000) (3467931887/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (23004621/200000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (755815587/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (949632141/2500000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (829303301/2000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp213 rp214 h1 h2
  have hx8r : (29530149333382073101/1024000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (118176742255257396137/4096000000000000000) := imul_nn (29530149333382073101/1024000000000000000) (118176742255257396137/4096000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3884785/1048576) (3899663/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (3801/1024) (7439/1048576) (by norm_num) hx8
  have hc8r : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2094690077/2500000000) := cos_encl2 _ (3801/1024) (isub (-8455577653/10000000000) (-2094690077/2500000000) (imul_py (-2104318723/2500000000) (-8417063069/10000000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-38302761/10000000000) (38302761/10000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5339174911/10000000000) := sin_encl2 _ (3801/1024) (iadd (-682342691/1250000000) (-5339174911/10000000000) (imul_py (-2699513077/5000000000) (-1079778057/2000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-29857687/5000000000) (29857687/5000000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8455577653/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2094690077/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-682342691/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5339174911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2847294067/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-277595887/1000000000) := imul_px (-2847294067/10000000000) (-277595887/1000000000) hp8 hc8 (by norm_num)
  have hi8 : (-919076319/5000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-176891681/1000000000) := imul_px (-919076319/5000000000) (-176891681/1000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1697063017/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-79020481/625000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (980187963/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (475519939/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp215 rp216 h1 h2
  have hx9r : (7800696555684592021/256000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (124870469954645355241/4096000000000000000) := imul_nn (7800696555684592021/256000000000000000) (124870469954645355241/4096000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1399515/262144) (1403429/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (10949/2048) (1957/262144) (by norm_num) hx9
  have hc9r : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (747785509/1250000000) := cos_encl2 _ (10949/2048) (isub (2930905013/5000000000) (747785509/1250000000) (imul_nn (740245567/1250000000) (2961064781/5000000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-6015451/1000000000) (6015451/1000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8013379547/10000000000) := sin_encl2 _ (10949/2048) (iadd (-506376611/625000000) (-8013379547/10000000000) (imul_py (-8057814931/10000000000) (-1007198799/1250000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-8842169/2000000000) (8842169/2000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (2930905013/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (747785509/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-506376611/625000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8013379547/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (2918839/16000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (947002061/5000000000) := imul_nn (2918839/16000000) (947002061/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1282559473/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1246935921/5000000000) := imul_px (-1282559473/5000000000) (-1246935921/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (63605679/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (314838213/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-30237151/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-116272147/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp217 rp218 h1 h2
  have hx10r : (3269901090559515511/102400000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (65429106709997660739/2048000000000000000) := imul_nn (3269901090559515511/102400000000000000) (65429106709997660739/2048000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (135449/262144) (139495/262144) hx10r (by norm_num)
  have hd10 := dtrig _ (537/1024) (2023/262144) (by norm_num) hx10
  have hc10r : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (543425929/625000000) := cos_encl2 _ (537/1024) (isub (8617276831/10000000000) (543425929/625000000) (imul_nn (8655916969/10000000000) (4328087363/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-19320069/5000000000) (19320069/5000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2536929889/5000000000) := sin_encl2 _ (537/1024) (iadd (988021797/2000000000) (2536929889/5000000000) (imul_nn (5006909833/10000000000) (500705893/1000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-4175053/625000000) (4175053/625000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8617276831/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (543425929/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (988021797/2000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2536929889/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1267913979/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (521018399/2000000000) := imul_nn (1267913979/5000000000) (521018399/2000000000) hp10 hc10 (by norm_num)
  have hi10 : (363434607/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1520201603/10000000000) := imul_nn (363434607/2500000000) (1520201603/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (665759829/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3234768421/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (53062213/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (87745591/625000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp219 rp220 h1 h2
  have hx11r : (17026255384498180117/512000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (136274786248454915553/4096000000000000000) := imul_nn (17026255384498180117/512000000000000000) (136274786248454915553/4096000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (963689/524288) (972183/524288) hx11r (by norm_num)
  have hd11 := dtrig _ (3781/2048) (4247/524288) (by norm_num) hx11
  have hc11r : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1320614817/5000000000) := cos_encl2 _ (3781/2048) (isub (-349653019/1250000000) (-1320614817/5000000000) (imul_py (-1359635751/5000000000) (-679795571/2500000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-1559053/200000000) (1559053/200000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4822602943/5000000000) := sin_encl2 _ (3781/2048) (iadd (600052199/625000000) (4822602943/5000000000) (imul_nn (962286267/1000000000) (12028973/12500000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-11013743/5000000000) (11013743/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-349653019/1250000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1320614817/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (600052199/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (4822602943/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-398651579/5000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-147773329/2000000000) := imul_px (-398651579/5000000000) (-147773329/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1342885297/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2749208749/10000000000) := imul_nn (1342885297/5000000000) (2749208749/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (932868079/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (155993861/625000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1767383001/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (830627641/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp221 rp222 h1 h2
  have hx12r : (35288159333626081663/1024000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (141219729814152578083/4096000000000000000) := imul_nn (35288159333626081663/1024000000000000000) (141219729814152578083/4096000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (99775/32768) (100321/32768) hx12r (by norm_num)
  have hd12 := dtrig _ (6253/2048) (273/32768) (by norm_num) hx12
  have hc12r : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1244160079/1250000000) := cos_encl2 _ (6253/2048) (isub (-1246041489/1250000000) (-1244160079/1250000000) (imul_py (-4980489561/5000000000) (-4980316711/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-735279/1000000000) (735279/1000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (30173067/312500000) := sin_encl2 _ (6253/2048) (iadd (31981269/400000000) (30173067/312500000) (imul_nn (882519619/10000000000) (3530201/40000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-41493947/5000000000) (41493947/5000000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1246041489/1250000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-1244160079/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (31981269/400000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (30173067/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-678701453/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-664646867/2500000000) := imul_px (-678701453/2500000000) (-664646867/2500000000) hp12 hc12 (by norm_num)
  have hi12 : (106780121/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (262957593/10000000000) := imul_nn (106780121/5000000000) (262957593/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-424534827/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-40671423/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (937081561/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (2208047899/5000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp223 rp224 h1 h2
  have hx13r : (36424845825297966399/1024000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (14576863693394735933/409600000000000000) := imul_nn (36424845825297966399/1024000000000000000) (14576863693394735933/409600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (544607/131072) (546849/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (8527/2048) (1121/131072) (by norm_num) hx13
  have hc13r : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-642950981/1250000000) := cos_encl2 _ (8527/2048) (isub (-5289729703/10000000000) (-642950981/1250000000) (imul_py (-5216764173/10000000000) (-2608286689/5000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-7296553/1000000000) (7296553/1000000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1697301131/2000000000) := sin_encl2 _ (8527/2048) (iadd (-1715210193/2000000000) (-1697301131/2000000000) (imul_py (-8531434321/10000000000) (-8531122299/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-11154161/2500000000) (11154161/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5289729703/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-642950981/1250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1715210193/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1697301131/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-345377509/2500000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-26333903/200000000) := imul_px (-345377509/2500000000) (-26333903/200000000) hp13 hc13 (by norm_num)
  have hi13 : (-559948293/2500000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-135777031/625000000) := imul_px (-559948293/2500000000) (-135777031/625000000) hp13 hs13 (by norm_num)
  have hS13 : (-223057969/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-739690421/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (94283317/625000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1121831651/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp225 rp226 h1 h2
  have hx14r : (468465664223161979/12800000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (18747533387426941789/512000000000000000) := imul_nn (468465664223161979/12800000000000000) (18747533387426941789/512000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (1358679/262144) (1363369/262144) hx14r (by norm_num)
  have hd14 := dtrig _ (10633/2048) (2345/262144) (by norm_num) hx14
  have hc14r : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (469277169/1000000000) := cos_encl2 _ (10633/2048) (isub (4533854629/10000000000) (469277169/1000000000) (imul_nn (2306610433/5000000000) (4613405453/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-79366237/10000000000) (79366237/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2207651841/2500000000) := sin_encl2 _ (10633/2048) (iadd (-1782700093/2000000000) (-2207651841/2500000000) (imul_py (-8872231407/10000000000) (-4435938211/5000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-20634529/5000000000) (20634529/5000000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4533854629/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (469277169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1782700093/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2207651841/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1115801119/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (73685717/625000000) := imul_nn (1115801119/10000000000) (73685717/625000000) hp14 hc14 (by norm_num)
  have hi14 : (-447870191/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-543312611/2500000000) := imul_px (-447870191/2000000000) (-543312611/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1114778571/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-30040937/1000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-730817883/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (35206429/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp227 rp228 h1 h2
  have hx15r : (38457020905839149471/1024000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (601176566323791029/16000000000000000) := imul_nn (38457020905839149471/1024000000000000000) (601176566323791029/16000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6437999/1048576) (6457233/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12593/2048) (9617/1048576) (by norm_num) hx15
  have hc15r : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2480570959/2500000000) := cos_encl2 _ (12593/2048) (isub (9897313771/10000000000) (2480570959/2500000000) (imul_nn (1981918081/2000000000) (4955003601/5000000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-6138317/5000000000) (6138317/5000000000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2436757/19531250) := sin_encl2 _ (12593/2048) (iadd (-1429454867/10000000000) (-2436757/19531250) (imul_py (-10708523/80000000) (-334627269/2500000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-22722373/2500000000) (22722373/2500000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9897313771/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2480570959/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1429454867/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-2436757/19531250) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (587027713/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2404371971/10000000000) := imul_nn (587027713/2500000000) (2404371971/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-173193051/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-295994363/10000000000) := imul_px (-173193051/5000000000) (-295994363/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1233332281/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2103962601/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-215440797/2000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-45116301/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp229 rp230 h1 h2
  have hx16r : (19686766222256897621/512000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (39392247418414964439/1024000000000000000) := imul_nn (19686766222256897621/512000000000000000) (39392247418414964439/1024000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (394053/524288) (403643/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (779/1024) (4795/524288) (by norm_num) hx16
  have hc16r : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1826575287/2500000000) := cos_encl2 _ (779/1024) (isub (448742873/625000000) (1826575287/2500000000) (imul_nn (7242942093/10000000000) (7243245023/10000000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-504449/80000000) (504449/80000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (435052313/625000000) := sin_encl2 _ (779/1024) (iadd (1365611807/2000000000) (435052313/625000000) (imul_nn (6894303847/10000000000) (1723648049/2500000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-16561203/2500000000) (16561203/2500000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (448742873/625000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1826575287/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1365611807/2000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (435052313/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (411498737/2500000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (855827637/5000000000) := imul_nn (411498737/2500000000) (855827637/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (62613533/400000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1630723007/10000000000) := imul_nn (62613533/400000000) (1630723007/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2879327229/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (30524943/80000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (24406717/500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (702570751/5000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp231 rp232 h1 h2
  have hx17r : (10058615674732243619/256000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (161014347556109675241/4096000000000000000) := imul_nn (10058615674732243619/256000000000000000) (161014347556109675241/4096000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (834711/524288) (844649/524288) hx17r (by norm_num)
  have hd17 := dtrig _ (205/128) (4969/524288) (by norm_num) hx17
  have hc17r : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-212868079/10000000000) := cos_encl2 _ (205/128) (isub (-804689/20000000) (-212868079/10000000000) (imul_py (-153806599/5000000000) (-307599381/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-47365651/5000000000) (47365651/5000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9998183027/10000000000) := sin_encl2 _ (205/128) (iadd (9757718/9765625) (9998183027/10000000000) (imul_nn (624676167/625000000) (9995267587/10000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-36443/125000000) (36443/125000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-804689/20000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-212868079/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9757718/9765625) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9998183027/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-11414193/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-47253529/10000000000) := imul_px (-11414193/1250000000) (-47253529/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2218053059/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2269123889/10000000000) := imul_nn (2218053059/10000000000) (2269123889/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (557602737/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1884182173/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2706187399/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3674265391/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp233 rp234 h1 h2
  have hx18r : (5130771166733759503/128000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (8213135868652390843/204800000000000000) := imul_nn (5130771166733759503/128000000000000000) (8213135868652390843/204800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (156301/65536) (157555/65536) hx18r (by norm_num)
  have hd18 := dtrig _ (613/256) (627/65536) (by norm_num) hx18
  have hc18r : (-925236981/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7271543731/10000000000) := cos_encl2 _ (613/256) (isub (-925236981/1250000000) (-7271543731/10000000000) (imul_py (-7336887681/10000000000) (-3668275949/5000000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-65008167/10000000000) (65008167/10000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6724351923/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (429065671/625000000) := sin_encl2 _ (613/256) (iadd (6724351923/10000000000) (429065671/625000000) (imul_nn (6794545841/10000000000) (3397428409/5000000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-35096959/5000000000) (35096959/5000000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-925236981/1250000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-7271543731/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6724351923/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (429065671/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-815185659/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-782947767/5000000000) := imul_px (-815185659/5000000000) (-782947767/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (724030071/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1512123657/10000000000) := imul_nn (724030071/5000000000) (1512123657/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1157642367/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (550617203/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4154247541/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (648298631/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp235 rp236 h1 h2
  have hx19r : (41813977943129251299/1024000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (20916926453132359027/512000000000000000) := imul_nn (41813977943129251299/1024000000000000000) (20916926453132359027/512000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1643535/524288) (1653745/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (805/256) (5105/524288) (by norm_num) hx19
  have hc19r : (-2500060739/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1999839329/2000000000) := cos_encl2 _ (805/256) (isub (-2500060739/2500000000) (-1999839329/2000000000) (imul_py (-1249994603/1250000000) (-9999482777/10000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-71533/2500000000) (71533/2500000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-2535113/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (67985201/10000000000) := sin_encl2 _ (805/256) (iadd (-2535113/200000000) (67985201/10000000000) (imul_py (-14692961/5000000000) (-29384527/10000000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-760701/78125000) (760701/78125000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-2500060739/2500000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1999839329/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-2535113/200000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (67985201/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-535307419/2500000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2092314347/10000000000) := imul_px (-535307419/2500000000) (-2092314347/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-27140637/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (363921/250000000) := imul_px (-27140637/10000000000) (363921/250000000) hp19 hs19 (by norm_num)
  have hS19 : (-983587309/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (22030893/2000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (515888363/1250000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (162529559/312500000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-410121/78125000) (468740827/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (894303057/156250000) (36080927217/5000000000) hT hI19 (by norm_num)
  have e3 := icmul (-10170840961/2500000000) (-39753972593/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (4124884079/2500000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (8219155667/2500000000) := iadd (4124884079/2500000000) (8219155667/2500000000) (iadd (178696563/31250000) (72630595261/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-13647033779/10000000000) (1528366309/10000000000) hT hS19 (by norm_num)
  have f2 := imul_py (-99143031/400000000) (-1934581361/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-515672103/10000000000) (6914499/250000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-5994516189/5000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (4522614187/10000000000) := isub (-5994516189/5000000000) (4522614187/10000000000) (isub (-5856226209/5000000000) (1001735521/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (19615447/200000000) (127553721/1250000000) hM hr19 (by norm_num)
  have u2 := imul_px (-376569713/10000000000) (100986301/5000000000) hT hi19 (by norm_num)
  have hY := iadd (604202637/10000000000) (122240237/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-14854519497/5000000000) (-14508279317/5000000000) hT hr19 (by norm_num)
  have v2 := imul_nx (-1387449/2000000000) (1293421/1000000000) hM hi19 (by norm_num)
  have hYI := isub (-7430493301/2500000000) (-29009621389/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-385524047971/2000000000) (-77028534317/400000000) hm hsq (by norm_num)
  have hwi := imul_nn (406293869/625000000) (8671722413/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (402919768699/10000000000) (103186941541/2500000000) hw hr19 (by norm_num)
  have g2 := imul_px (-2941951/1250000000) (1577911/1250000000) hwi hi19 (by norm_num)
  have hZ := iadd (402896233091/10000000000) (103190097363/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-928407469/5000000000) (-272030237/2000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (-1403002971/5000000000) (5231684121/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-7088499059/10000000000) (1445854757/10000000000) g3 g4 (by norm_num)
  have hPR2 : (137932999/78125000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (2149054621/625000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2484688407/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (9694971129/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (137932999/78125000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2484688407/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (67/128) (17/32) (56831/4096) (898075/4194304) (137932999/78125000) (2484688407/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (56831/4096) ≤ t) (h4 : t ≤ (28429/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56831/4096) ≤ t ∧ t ≤ (28429/2048) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp201 rp202 h1 h2
  have hx2r : (19696123709174662317/2048000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (9852740598081974893/1024000000000000000) := imul_nn (19696123709174662317/2048000000000000000) (9852740598081974893/1024000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3496017/1048576) (3500975/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6833/2048) (2479/1048576) (by norm_num) hx2
  have hc2r : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1961239081/2000000000) := cos_encl2 _ (6833/2048) (isub (-490768849/500000000) (-1961239081/2000000000) (imul_py (-4905399951/5000000000) (-9810772483/10000000000) pt54.1 hd2.1 (by norm_num)) (imul_nx (-2288539/5000000000) (2288539/5000000000) pt54.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-956414263/5000000000) := sin_encl2 _ (6833/2048) (iadd (-979611257/5000000000) (-956414263/5000000000) (imul_py (-968014113/5000000000) (-968011407/5000000000) pt54.2 hd2.1 (by norm_num)) (imul_nx (-1449643/625000000) (1449643/625000000) pt54.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-490768849/500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1961239081/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-979611257/5000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-956414263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6828678769/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6785443897/10000000000) := imul_px (-6828678769/10000000000) (-6785443897/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1363055257/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1323590863/10000000000) := imul_px (-1363055257/10000000000) (-1323590863/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (3171321231/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3214556103/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1363055257/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1323590863/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp203 rp204 h1 h2
  have hx3r : (31217617488622196459/2048000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (31232448754570972571/2048000000000000000) := imul_nn (31217617488622196459/2048000000000000000) (31232448754570972571/2048000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (1403257/524288) (1407111/524288) hx3r (by norm_num)
  have hd3 := dtrig _ (5489/2048) (1927/524288) (by norm_num) hx3
  have hc3r : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8937801537/10000000000) := cos_encl2 _ (5489/2048) (isub (-1121323699/1250000000) (-8937801537/10000000000) (imul_py (-4477112903/5000000000) (-8954165323/10000000000) pt55.1 hd3.1 (by norm_num)) (imul_px (-8181893/5000000000) (8181893/5000000000) pt55.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4485083437/10000000000) := sin_encl2 _ (5489/2048) (iadd (4419231549/10000000000) (4485083437/10000000000) (imul_nn (556517807/1250000000) (445217253/1000000000) pt55.2 hd3.1 (by norm_num)) (imul_nx (-32910907/10000000000) (32910907/10000000000) pt55.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1121323699/1250000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8937801537/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4419231549/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4485083437/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5047519007/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-498608793/1000000000) := imul_px (-5047519007/10000000000) (-498608793/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (2465335239/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2523640577/10000000000) := imul_nn (2465335239/10000000000) (2523640577/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-117262361/625000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1771531827/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (551139991/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (600024857/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp205 rp206 h1 h2
  have hx4r : (39392247418375751049/2048000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (1970548119615132731/102400000000000000) := imul_nn (39392247418375751049/2048000000000000000) (1970548119615132731/102400000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (100909/262144) (103379/262144) hx4r (by norm_num)
  have hd4 := dtrig _ (399/1024) (1235/262144) (by norm_num) hx4
  have hc4r : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4634161279/5000000000) := cos_encl2 _ (399/1024) (isub (4616214019/5000000000) (4634161279/5000000000) (imul_nn (9250323969/10000000000) (9250426627/10000000000) pt56.1 hd4.1 (by norm_num)) (imul_px (-17895931/10000000000) (17895931/10000000000) pt56.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (3842212441/10000000000) := sin_encl2 _ (399/1024) (iadd (234688123/625000000) (3842212441/10000000000) (imul_nn (1899295063/5000000000) (3798632283/10000000000) pt56.2 hd4.1 (by norm_num)) (imul_px (-21790079/5000000000) (21790079/5000000000) pt56.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (4616214019/5000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (4634161279/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (234688123/625000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (3842212441/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (442050029/1000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (1121503139/2500000000) := imul_nn (442050029/1000000000) (1121503139/2500000000) hp4 hc4 (by norm_num)
  have hi4 : (1797904363/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1859690699/10000000000) := imul_nn (1797904363/10000000000) (1859690699/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (1272151257/5000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2714480729/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (580036869/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3059740413/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp207 rp208 h1 h2
  have hx5r : (91465966001489313777/4096000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (4575471041261433071/204800000000000000) := imul_nn (91465966001489313777/4096000000000000000) (4575471041261433071/204800000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3650093/1048576) (3661267/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (1785/512) (5587/1048576) (by norm_num) hx5
  have hc5r : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9393508769/10000000000) := cos_encl2 _ (1785/512) (isub (-4714827641/5000000000) (-9393508769/10000000000) (imul_py (-1176456103/1250000000) (-9411515227/10000000000) pt57.1 hd5.1 (by norm_num)) (imul_nx (-9003229/5000000000) (9003229/5000000000) pt57.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-832320581/2500000000) := sin_encl2 _ (1785/512) (iadd (-1714812093/5000000000) (-832320581/2500000000) (imul_py (-3379477241/10000000000) (-3379429269/10000000000) pt57.2 hd5.1 (by norm_num)) (imul_nx (-10029389/2000000000) (10029389/2000000000) pt57.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-4714827641/5000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9393508769/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-1714812093/5000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-832320581/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4060961381/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1997422149/5000000000) := imul_px (-4060961381/10000000000) (-1997422149/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-738498437/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-707933789/5000000000) := imul_px (-738498437/5000000000) (-707933789/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1516658867/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1280363569/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1423187471/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (328774567/2000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp209 rp210 h1 h2
  have hx6r : (101827482395646513551/4096000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (10187585990141935481/409600000000000000) := imul_nn (101827482395646513551/4096000000000000000) (10187585990141935481/409600000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6302641/1048576) (6315087/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6161/1024) (6223/1048576) (by norm_num) hx6
  have hc6r : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9662399193/10000000000) := cos_encl2 _ (6161/1024) (isub (2407740197/2500000000) (9662399193/10000000000) (imul_nn (1205824381/1250000000) (9646764933/10000000000) pt58.1 hd6.1 (by norm_num)) (imul_nx (-781713/500000000) (781713/500000000) pt58.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1288538397/5000000000) := sin_encl2 _ (6161/1024) (iadd (-672906199/2500000000) (-1288538397/5000000000) (imul_py (-329296749/1250000000) (-1317163799/5000000000) pt58.2 hd6.1 (by norm_num)) (imul_px (-14312701/2500000000) (14312701/2500000000) pt58.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2407740197/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9662399193/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-672906199/2500000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-1288538397/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3717719419/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (945608973/2500000000) := imul_nn (3717719419/10000000000) (945608973/2500000000) hp6 hc6 (by norm_num)
  have hi6 : (-526830761/5000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-124349593/1250000000) := imul_px (-526830761/5000000000) (-124349593/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (275132569/1250000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2502072323/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (369525949/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (649076091/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp211 rp212 h1 h2
  have hx7r : (110588019680909412949/4096000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (13830069906879705879/512000000000000000) := imul_nn (110588019680909412949/4096000000000000000) (13830069906879705879/512000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (61145/32768) (61575/32768) hx7r (by norm_num)
  have hd7 := dtrig _ (3835/2048) (215/32768) (by norm_num) hx7
  have hc7r : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1454660523/5000000000) := cos_encl2 _ (3835/2048) (isub (-3034681077/10000000000) (-1454660523/5000000000) (imul_py (-2972033049/10000000000) (-1485984537/5000000000) pt59.1 hd7.1 (by norm_num)) (imul_px (-15662007/2500000000) (15662007/2500000000) pt59.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (597977659/625000000) := sin_encl2 _ (3835/2048) (iadd (9528436339/10000000000) (597977659/625000000) (imul_nn (4773968339/5000000000) (1909628441/2000000000) pt59.2 hd7.1 (by norm_num)) (imul_nx (-19500339/10000000000) (19500339/10000000000) pt59.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3034681077/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1454660523/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (9528436339/10000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (597977659/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-1095865357/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-206948889/2000000000) := imul_px (-1095865357/10000000000) (-206948889/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3388933849/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (17275041/50000000) := imul_nn (3388933849/10000000000) (17275041/50000000) hp7 hs7 (by norm_num)
  have hS7 : (221039039/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (733663939/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1879229899/5000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4104084291/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp213 rp214 h1 h2
  have hx8r : (118176742255153622731/4096000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (59116443588441387883/2048000000000000000) := imul_nn (118176742255153622731/4096000000000000000) (59116443588441387883/2048000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3899653/1048576) (3914491/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (7631/2048) (7419/1048576) (by norm_num) hx8
  have hc8r : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8300734551/10000000000) := cos_encl2 _ (7631/2048) (isub (-2094755441/2500000000) (-8300734551/10000000000) (imul_py (-8339982533/10000000000) (-4169886891/5000000000) pt60.1 hd8.1 (by norm_num)) (imul_nx (-39039231/10000000000) (39039231/10000000000) pt60.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5458524759/10000000000) := sin_encl2 _ (7631/2048) (iadd (-1394169697/2500000000) (-5458524759/10000000000) (imul_py (-1379417707/2500000000) (-5517532719/10000000000) pt60.2 hd8.1 (by norm_num)) (imul_nx (-1475199/250000000) (1475199/250000000) pt60.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-2094755441/2500000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8300734551/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-1394169697/2500000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5458524759/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1410757487/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2750108233/10000000000) := imul_px (-1410757487/5000000000) (-2750108233/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1877866313/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1808458491/10000000000) := imul_px (-1877866313/10000000000) (-1808458491/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1716319779/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-256556071/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (376118697/2000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (11478129/50000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp215 rp216 h1 h2
  have hx9r : (31217617488635381251/1024000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (62464897509116728619/2048000000000000000) := imul_nn (31217617488635381251/1024000000000000000) (62464897509116728619/2048000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (1403257/262144) (1407111/262144) hx9r (by norm_num)
  have hd9 := dtrig _ (5489/1024) (1927/262144) (by norm_num) hx9
  have hc9r : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (380890123/625000000) := cos_encl2 _ (5489/1024) (isub (597685887/1000000000) (380890123/625000000) (imul_nn (6035468883/10000000000) (1207126391/2000000000) pt61.1 hd9.1 (by norm_num)) (imul_nx (-58610013/10000000000) (58610013/10000000000) pt61.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7928568753/10000000000) := sin_encl2 _ (5489/1024) (iadd (-8017519089/10000000000) (-7928568753/10000000000) (imul_py (-7973151631/10000000000) (-7972936211/10000000000) pt61.2 hd9.1 (by norm_num)) (imul_px (-22183729/5000000000) (22183729/5000000000) pt61.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (597685887/1000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (380890123/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8017519089/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-7928568753/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (232509891/1250000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (385890047/2000000000) := imul_nn (232509891/1250000000) (385890047/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1269181973/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1233738789/5000000000) := imul_px (-1269181973/5000000000) (-1233738789/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (143759349/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (16166747/250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-657770461/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-85925889/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp217 rp218 h1 h2
  have hx10r : (13085821341989143441/409600000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (32730095804376546201/1024000000000000000) := imul_nn (13085821341989143441/409600000000000000) (32730095804376546201/1024000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (34857/65536) (35863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1105/2048) (503/65536) (by norm_num) hx10
  have hc10r : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (269338337/312500000) := cos_encl2 _ (1105/2048) (isub (2134927901/2500000000) (269338337/312500000) (imul_nn (2144785711/2500000000) (1072424443/1250000000) pt62.1 hd10.1 (by norm_num)) (imul_px (-985781/250000000) (985781/250000000) pt62.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2601677369/5000000000) := sin_encl2 _ (1105/2048) (iadd (126787669/250000000) (2601677369/5000000000) (imul_nn (321084693/625000000) (513750641/1000000000) pt62.2 hd10.1 (by norm_num)) (imul_px (-8231041/1250000000) (8231041/1250000000) pt62.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (2134927901/2500000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (269338337/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (126787669/250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (2601677369/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2513002641/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (258232487/1000000000) := imul_nn (2513002641/10000000000) (258232487/1000000000) hp10 hc10 (by norm_num)
  have hi10 : (746202593/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (779500081/5000000000) := imul_nn (746202593/5000000000) (779500081/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (265676199/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (12915979/40000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (33385389/400000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (43348387/312500000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp219 rp220 h1 h2
  have hx11r : (68137393124175485827/2048000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (68169764710410247827/2048000000000000000) := imul_nn (68137393124175485827/2048000000000000000) (68169764710410247827/2048000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1944355/1048576) (1961181/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1907/1024) (8413/1048576) (by norm_num) hx11
  have hc11r : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2797032539/10000000000) := cos_encl2 _ (1907/1024) (isub (-2950820491/10000000000) (-2797032539/10000000000) (imul_py (-2873972767/10000000000) (-2873880263/10000000000) pt63.1 hd11.1 (by norm_num)) (imul_px (-19211931/2500000000) (19211931/2500000000) pt63.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9601173303/10000000000) := sin_encl2 _ (1907/1024) (iadd (9554747743/10000000000) (9601173303/10000000000) (imul_nn (478890319/500000000) (4789057333/5000000000) pt63.2 hd11.1 (by norm_num)) (imul_nx (-23058637/10000000000) (23058637/10000000000) pt63.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2950820491/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2797032539/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (9554747743/10000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9601173303/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-841083291/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-195612871/2500000000) := imul_px (-841083291/10000000000) (-195612871/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (534575587/2000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2736657979/10000000000) := imul_nn (534575587/2000000000) (2736657979/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (1815678699/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1223271633/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (175375633/500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4123806363/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp221 rp222 h1 h2
  have hx12r : (141219729814048577353/4096000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (70643411146848439097/2048000000000000000) := imul_nn (141219729814048577353/4096000000000000000) (70643411146848439097/2048000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (802565/262144) (806907/262144) hx12r (by norm_num)
  have hd12 := dtrig _ (6287/2048) (2171/262144) (by norm_num) hx12
  have hc12r : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9967976907/10000000000) := cos_encl2 _ (6287/2048) (isub (-9980196063/10000000000) (-9967976907/10000000000) (imul_py (-9974257511/10000000000) (-9973915459/10000000000) pt64.1 hd12.1 (by norm_num)) (imul_px (-742319/1250000000) (742319/1250000000) pt64.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (99959037/1250000000) := sin_encl2 _ (6287/2048) (iadd (158609983/2500000000) (99959037/1250000000) (imul_nn (358521909/5000000000) (71706841/1000000000) pt64.2 hd12.1 (by norm_num)) (imul_nx (-41301943/5000000000) (41301943/5000000000) pt64.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9980196063/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9967976907/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (158609983/2500000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (99959037/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2718036931/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2662512941/10000000000) := imul_px (-2718036931/10000000000) (-2662512941/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (84731563/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (6805787/312500000) := imul_nn (84731563/5000000000) (6805787/312500000) hp12 hs12 (by norm_num)
  have hS12 : (-112794779/1250000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-8638787/400000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1838487893/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4341591547/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp223 rp224 h1 h2
  have hx13r : (145768636933843301769/4096000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (7291894528329942247/204800000000000000) := imul_nn (145768636933843301769/4096000000000000000) (7291894528329942247/204800000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (1093695/262144) (1098177/262144) hx13r (by norm_num)
  have hd13 := dtrig _ (4281/1024) (2241/262144) (by norm_num) hx13
  have hc13r : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-15613559/31250000) := cos_encl2 _ (4281/1024) (isub (-5143893047/10000000000) (-15613559/31250000) (imul_py (-2535104299/5000000000) (-5070023329/10000000000) pt65.1 hd13.1 (by norm_num)) (imul_nx (-73684449/10000000000) (73684449/10000000000) pt65.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1715135801/2000000000) := sin_encl2 _ (4281/1024) (iadd (-8662681717/10000000000) (-1715135801/2000000000) (imul_py (-8619337839/10000000000) (-8619022883/10000000000) pt65.2 hd13.1 (by norm_num)) (imul_nx (-21671939/5000000000) (21671939/5000000000) pt65.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-5143893047/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-15613559/31250000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8662681717/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-1715135801/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-268684423/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-639498127/5000000000) := imul_px (-268684423/2000000000) (-639498127/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-141401149/625000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2195259687/10000000000) := imul_px (-141401149/625000000) (-2195259687/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2245780347/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1494965929/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (707278701/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (107316593/500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp225 rp226 h1 h2
  have hx14r : (1874753338741392749/51200000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (9378220102957198151/256000000000000000) := imul_nn (1874753338741392749/51200000000000000) (9378220102957198151/256000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (2726411/524288) (2735605/524288) hx14r (by norm_num)
  have hd14 := dtrig _ (2667/512) (4597/524288) (by norm_num) hx14
  have hc14r : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2420719631/5000000000) := cos_encl2 _ (2667/512) (isub (4687076467/10000000000) (2420719631/5000000000) (imul_nn (2382083147/5000000000) (952869887/2000000000) pt66.1 hd14.1 (by norm_num)) (imul_nx (-77089827/10000000000) (77089827/10000000000) pt66.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8749985103/10000000000) := sin_encl2 _ (2667/512) (iadd (-8833871479/10000000000) (-8749985103/10000000000) (imul_py (-4396048637/5000000000) (-2197939827/2500000000) pt66.2 hd14.1 (by norm_num)) (imul_px (-8354841/2000000000) (8354841/2000000000) pt66.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4687076467/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2420719631/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8833871479/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8749985103/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1153509673/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (121632143/1000000000) := imul_nn (1153509673/10000000000) (121632143/1000000000) hp14 hc14 (by norm_num)
  have hi14 : (-443869131/2000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1076704479/5000000000) := imul_px (-443869131/2000000000) (-1076704479/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-546135337/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-278644499/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-804788253/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-3538549/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp227 rp228 h1 h2
  have hx15r : (153901200978786332201/4096000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (300731090496719311/8000000000000000) := imul_nn (153901200978786332201/4096000000000000000) (300731090496719311/8000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3228325/524288) (3237723/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (12629/2048) (4699/524288) (by norm_num) hx15
  have hc15r : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9942438461/10000000000) := cos_encl2 _ (12629/2048) (isub (396846861/400000000) (9942438461/10000000000) (imul_nn (310362673/312500000) (198640089/200000000) pt67.1 hd15.1 (by norm_num)) (imul_nx (-10434011/10000000000) (10434011/10000000000) pt67.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-21502091/200000000) := sin_encl2 _ (12629/2048) (iadd (-626592549/5000000000) (-21502091/200000000) (imul_py (-291042051/2500000000) (-291030361/2500000000) pt67.2 hd15.1 (by norm_num)) (imul_px (-44508447/5000000000) (44508447/5000000000) pt67.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (396846861/400000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (9942438461/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-626592549/5000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-21502091/200000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (14711069/62500000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (301156981/1250000000) := imul_nn (14711069/62500000) (301156981/1250000000) hp15 hc15 (by norm_num)
  have hi15 : (-151836169/5000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-255065639/10000000000) := imul_px (-151836169/5000000000) (-255065639/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (630750183/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2130611349/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1108460591/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-262142737/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp229 rp230 h1 h2
  have hx16r : (78784494836777814851/2048000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (19705481196145044501/512000000000000000) := imul_nn (78784494836777814851/2048000000000000000) (19705481196145044501/512000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (403415/524288) (413225/524288) hx16r (by norm_num)
  have hd16 := dtrig _ (1595/2048) (4905/524288) (by norm_num) hx16
  have hc16r : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (448951599/625000000) := cos_encl2 _ (1595/2048) (isub (3525740713/5000000000) (448951599/625000000) (imul_nn (3558598881/5000000000) (55605541/78125000) pt68.1 hd16.1 (by norm_num)) (imul_px (-4107271/625000000) (4107271/625000000) pt68.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3545453757/5000000000) := sin_encl2 _ (1595/2048) (iadd (1739355937/2500000000) (3545453757/5000000000) (imul_nn (7024011927/10000000000) (1404863867/2000000000) pt68.2 hd16.1 (by norm_num)) (imul_px (-66588179/10000000000) (66588179/10000000000) pt68.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3525740713/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (448951599/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1739355937/2500000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (3545453757/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (808279049/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (67312889/400000000) := imul_nn (808279049/5000000000) (67312889/400000000) hp16 hc16 (by norm_num)
  have hi16 : (49843603/312500000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (103824673/625000000) := imul_nn (49843603/312500000) (103824673/625000000) hp16 hs16 (by norm_num)
  have hS16 : (89939327/312500000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1906716787/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (97306941/2000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1399052031/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp231 rp232 h1 h2
  have hx17r : (40253586889001347589/1024000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (80545422158199608619/2048000000000000000) := imul_nn (40253586889001347589/1024000000000000000) (80545422158199608619/2048000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (422321/262144) (427343/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (3319/2048) (2511/262144) (by norm_num) hx17
  have hc17r : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-80438879/2000000000) := cos_encl2 _ (3319/2048) (isub (-593553741/10000000000) (-80438879/2000000000) (imul_py (-497885489/10000000000) (-497862647/10000000000) pt69.1 hd17.1 (by norm_num)) (imul_px (-23917063/2500000000) (23917063/2500000000) pt69.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9992366911/10000000000) := sin_encl2 _ (3319/2048) (iadd (9982370523/10000000000) (9992366911/10000000000) (imul_nn (4993569811/5000000000) (2496899453/2500000000) pt69.2 hd17.1 (by norm_num)) (imul_nx (-4769099/10000000000) (4769099/10000000000) pt69.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-593553741/10000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-80438879/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9982370523/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9992366911/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-67354587/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-89281139/10000000000) := imul_px (-67354587/5000000000) (-89281139/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (110796847/500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (22678039/100000000) := imul_nn (110796847/500000000) (22678039/100000000) hp17 hs17 (by norm_num)
  have hS17 : (274334929/1000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (744830487/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (540494329/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3666855931/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp233 rp234 h1 h2
  have hx18r : (20532839671617934393/512000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (4108518935262775937/102400000000000000) := imul_nn (20532839671617934393/512000000000000000) (4108518935262775937/102400000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2520773/1048576) (2540859/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (4943/2048) (10043/1048576) (by norm_num) hx18
  have hc18r : (-1505734681/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1480174377/2000000000) := cos_encl2 _ (4943/2048) (isub (-1505734681/2000000000) (-1480174377/2000000000) (imul_py (-3732471921/5000000000) (-933075181/1250000000) pt70.1 hd18.1 (by norm_num)) (imul_px (-63729563/10000000000) (63729563/10000000000) pt70.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (3291057291/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3362707263/5000000000) := sin_encl2 _ (4943/2048) (iadd (3291057291/5000000000) (3362707263/5000000000) (imul_nn (6653611957/10000000000) (6653917151/10000000000) pt70.2 hd18.1 (by norm_num)) (imul_nx (-571979/80000000) (571979/80000000) pt70.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1505734681/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-1480174377/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (3291057291/5000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (3362707263/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-414573963/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1593745793/10000000000) := imul_px (-414573963/2500000000) (-1593745793/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (283485989/2000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (185170853/1250000000) := imul_nn (283485989/2000000000) (185170853/1250000000) hp18 hs18 (by norm_num)
  have hS18 : (542526719/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1065203321/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (411990159/1000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (1029644551/2000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp235 rp236 h1 h2
  have hx19r : (167335411624954473669/4096000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (10463431967343524393/256000000000000000) := imul_nn (167335411624954473669/4096000000000000000) (10463431967343524393/256000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3307477/1048576) (3328043/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (405/128) (10283/1048576) (by norm_num) hx19
  have hc19r : (-9999678987/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9994791557/10000000000) := cos_encl2 _ (405/128) (isub (-9999678987/10000000000) (-9994791557/10000000000) (imul_py (-9997475637/10000000000) (-9996994907/10000000000) pt71.1 hd19.1 (by norm_num)) (imul_nx (-44067/200000000) (44067/200000000) pt71.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-80680283/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-126627177/10000000000) := sin_encl2 _ (405/128) (iadd (-80680283/2500000000) (-126627177/10000000000) (imul_py (-224679557/10000000000) (-14041797/625000000) pt71.2 hd19.1 (by norm_num)) (imul_nx (-3921663/400000000) (3921663/400000000) pt71.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-9999678987/10000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9994791557/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-80680283/2500000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-126627177/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-53527723/250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-209139259/1000000000) := imul_px (-53527723/250000000) (-209139259/1000000000) hp19 hc19 (by norm_num)
  have hi19 : (-8637541/1250000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-13248257/5000000000) := imul_px (-8637541/1250000000) (-13248257/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-528027741/5000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (9753513/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2025400631/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5121726241/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-3718527/2000000000) (503276441/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (11240775709/2000000000) (8887057819/1250000000) hT hI19 (by norm_num)
  have e3 := icmul (-1017026737/250000000) (-3973645921/1000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (1550421643/1000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (31863279783/10000000000) := iadd (1550421643/1000000000) (31863279783/10000000000) (iadd (5618528591/1000000000) (71599738993/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-1465947329/1000000000) (27078381/500000000) hT hS19 (by norm_num)
  have f2 := imul_py (-1220411331/5000000000) (-1898813091/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (-164113279/1250000000) (-251716883/5000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-12257226433/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (2147648257/5000000000) := isub (-12257226433/10000000000) (2147648257/5000000000) (isub (-12760660199/10000000000) (1491195141/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (245085069/2500000000) (51018611/500000000) hM hr19 (by norm_num)
  have u2 := imul_px (-959205677/10000000000) (-183816331/5000000000) hT hi19 (by norm_num)
  have hY := iadd (21134599/10000000000) (326369779/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-29721477289/10000000000) (-3627195199/1250000000) hT hr19 (by norm_num)
  have v2 := imul_nx (155253/125000000) (16465313/5000000000) hM hi19 (by norm_num)
  have hYI := isub (-5950881583/2000000000) (-3628747729/1250000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1929449865819/10000000000) (-1927542114853/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6503791809/10000000000) (4337921143/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (403124729591/10000000000) (2581976449/62500000) hw hr19 (by norm_num)
  have g2 := imul_px (-11990071/2000000000) (-17232781/10000000000) hwi hi19 (by norm_num)
  have hZ := iadd (100766194809/2500000000) (413098999059/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1857592331/10000000000) (-1360198199/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_nx (5107314663/10000000000) (13332561859/10000000000) hw hi19 (by norm_num)
  have hZI := isub (-1519015419/1000000000) (-3233756431/5000000000) g3 g4 (by norm_num)
  have hPR2 : (1694567463/1000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (168322751/50000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2191140999/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (4786033547/2500000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (1694567463/1000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2191140999/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (67/128) (17/32) (28429/2048) (898075/4194304) (1694567463/1000000000) (2191140999/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

end RB2_H_c27
end EM

#print axioms EM.RB2_H_c27.tile0
#print axioms EM.RB2_H_c27.tile1
#print axioms EM.RB2_H_c27.tile2
#print axioms EM.RB2_H_c27.tile3
#print axioms EM.RB2_H_c27.tile4
#print axioms EM.RB2_H_c27.tile5
#print axioms EM.RB2_H_c27.tile6
#print axioms EM.RB2_H_c27.tile7
#print axioms EM.RB2_H_c27.tile8
#print axioms EM.RB2_H_c27.tile9
