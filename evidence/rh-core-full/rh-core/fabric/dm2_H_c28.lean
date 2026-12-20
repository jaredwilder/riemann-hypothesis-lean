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
namespace RB2_H_c28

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

theorem pt0 : ((-9802197261/10000000000) ≤ Real.cos (3421/1024) ∧ Real.cos (3421/1024) ≤ (-490109863/500000000)) ∧ ((-98956163/500000000) ≤ Real.sin (3421/1024) ∧ Real.sin (3421/1024) ≤ (-1979123259/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp1 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (67/128) 67 128 (11672111/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp2 : (((2:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (11735495/16777216) :=
  rpow_hi 2 (by norm_num) (33/64) 66 128 (11735495/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt3 : ((-898659403/1000000000) ≤ Real.cos (43/16) ∧ Real.cos (43/16) ≤ (-8986594029/10000000000)) ∧ ((438647099/1000000000) ≤ Real.sin (43/16) ∧ Real.sin (43/16) ≤ (4386470991/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp4 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (67/128) 67 128 (9440101/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp5 : (((3:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4760739/8388608) :=
  rpow_hi 3 (by norm_num) (33/64) 66 128 (4760739/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt6 : ((1843336671/2000000000) ≤ Real.cos (51/128) ∧ Real.cos (51/128) ≤ (2304170839/2500000000)) ∧ ((3879787097/10000000000) ≤ Real.sin (51/128) ∧ Real.sin (51/128) ≤ (1939893549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp7 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (67/128) 67 128 (8120429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp8 : (((4:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2052215/4194304) :=
  rpow_hi 4 (by norm_num) (33/64) 66 128 (2052215/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt9 : ((-9374803523/10000000000) ≤ Real.cos (3581/1024) ∧ Real.cos (3581/1024) ≤ (-4687401761/5000000000)) ∧ ((-435047751/1250000000) ≤ Real.sin (3581/1024) ∧ Real.sin (3581/1024) ≤ (-3480382007/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp10 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (67/128) 67 128 (3612623/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp11 : (((5:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (7316673/16777216) :=
  rpow_hi 5 (by norm_num) (33/64) 66 128 (7316673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt12 : ((9676973413/10000000000) ≤ Real.cos (6173/1024) ∧ Real.cos (6173/1024) ≤ (4838486707/5000000000)) ∧ ((-2521147667/10000000000) ≤ Real.sin (6173/1024) ∧ Real.sin (6173/1024) ≤ (-1260573833/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp13 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (67/128) 67 128 (820949/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp14 : (((6:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3330089/8388608) :=
  rpow_hi 6 (by norm_num) (33/64) 66 128 (3330089/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt15 : ((-1548824977/5000000000) ≤ Real.cos (1931/1024) ∧ Real.cos (1931/1024) ≤ (-3097649953/10000000000)) ∧ ((9508131507/10000000000) ≤ Real.sin (1931/1024) ∧ Real.sin (1931/1024) ≤ (2377032877/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp16 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (67/128) 67 128 (378655/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp17 : (((7:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (6151293/16777216) :=
  rpow_hi 7 (by norm_num) (33/64) 66 128 (6151293/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt18 : ((-4131884267/5000000000) ≤ Real.cos (7659/2048) ∧ Real.cos (7659/2048) ≤ (-8263768533/10000000000)) ∧ ((-5631174801/10000000000) ≤ Real.sin (7659/2048) ∧ Real.sin (7659/2048) ≤ (-14077937/25000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp19 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (67/128) 67 128 (5649481/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp20 : (((8:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5742015/16777216) :=
  rpow_hi 8 (by norm_num) (33/64) 66 128 (5742015/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt21 : ((6151774449/10000000000) ≤ Real.cos (43/8) ∧ Real.cos (43/8) ≤ (123035489/200000000)) ∧ ((-1970971701/2500000000) ≤ Real.sin (43/8) ∧ Real.sin (43/8) ≤ (-7883886803/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp22 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (67/128) 67 128 (2655849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp23 : (((9:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2701835/8388608) :=
  rpow_hi 9 (by norm_num) (33/64) 66 128 (2701835/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt24 : ((1700130137/2000000000) ≤ Real.cos (71/128) ∧ Real.cos (71/128) ≤ (4250325343/5000000000)) ∧ ((1053355361/2000000000) ≤ Real.sin (71/128) ∧ Real.sin (71/128) ≤ (2633388403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp25 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (67/128) 67 128 (5026691/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp26 : (((10:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (5117939/16777216) :=
  rpow_hi 10 (by norm_num) (33/64) 66 128 (5117939/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt27 : ((-30232739/100000000) ≤ Real.cos (1923/1024) ∧ Real.cos (1923/1024) ≤ (-3023273899/10000000000)) ∧ ((595752593/625000000) ≤ Real.sin (1923/1024) ∧ Real.sin (1923/1024) ≤ (9532041489/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp28 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (67/128) 67 128 (4782067/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp29 : (((11:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2436251/8388608) :=
  rpow_hi 11 (by norm_num) (33/64) 66 128 (2436251/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt30 : ((-9984516517/10000000000) ≤ Real.cos (395/128) ∧ Real.cos (395/128) ≤ (-2496129129/2500000000)) ∧ ((556264261/10000000000) ≤ Real.sin (395/128) ∧ Real.sin (395/128) ≤ (278132131/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp31 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (67/128) 67 128 (4569153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp32 : (((12:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (4658727/16777216) :=
  rpow_hi 12 (by norm_num) (33/64) 66 128 (4658727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt33 : ((-2463211003/5000000000) ≤ Real.cos (2149/512) ∧ Real.cos (2149/512) ≤ (-985284401/2000000000)) ∧ ((-8702319589/10000000000) ≤ Real.sin (2149/512) ∧ Real.sin (2149/512) ≤ (-2175579897/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp34 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (67/128) 67 128 (4381673/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp35 : (((13:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2235183/8388608) :=
  rpow_hi 13 (by norm_num) (33/64) 66 128 (2235183/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt36 : ((491815401/1000000000) ≤ Real.cos (669/128) ∧ Real.cos (669/128) ≤ (4918154011/10000000000)) ∧ ((-1741398991/2000000000) ≤ Real.sin (669/128) ∧ Real.sin (669/128) ≤ (-4353497477/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp37 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (67/128) 67 128 (2107479/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp38 : (((14:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (268923/1048576) :=
  rpow_hi 14 (by norm_num) (33/64) 66 128 (268923/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt39 : ((9951414807/10000000000) ≤ Real.cos (6333/1024) ∧ Real.cos (6333/1024) ≤ (1243926851/1250000000)) ∧ ((-984552353/10000000000) ≤ Real.sin (6333/1024) ∧ Real.sin (6333/1024) ≤ (-30767261/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp40 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (67/128) 67 128 (4065457/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp41 : (((15:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2076195/8388608) :=
  rpow_hi 15 (by norm_num) (33/64) 66 128 (2076195/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt42 : ((1397191503/2000000000) ≤ Real.cos (1633/2048) ∧ Real.cos (1633/2048) ≤ (1746489379/2500000000)) ∧ ((7155165797/10000000000) ≤ Real.sin (1633/2048) ∧ Real.sin (1633/2048) ≤ (3577582899/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp43 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (67/128) 67 128 (982603/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp44 : (((16:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (2008241/8388608) :=
  rpow_hi 16 (by norm_num) (33/64) 66 128 (2008241/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt45 : ((-683105909/10000000000) ≤ Real.cos (3357/2048) ∧ Real.cos (3357/2048) ≤ (-170776477/2500000000)) ∧ ((9976641033/10000000000) ≤ Real.sin (3357/2048) ∧ Real.sin (3357/2048) ≤ (4988320517/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp46 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (67/128) 67 128 (3807645/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp47 : (((17:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (1946435/8388608) :=
  rpow_hi 17 (by norm_num) (33/64) 66 128 (1946435/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt48 : ((-7590293037/10000000000) ≤ Real.cos (2491/1024) ∧ Real.cos (2491/1024) ≤ (-1897573259/2500000000)) ∧ ((1302112923/2000000000) ≤ Real.sin (2491/1024) ∧ Real.sin (2491/1024) ≤ (813820577/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp49 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (67/128) 67 128 (923853/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp50 : (((18:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3779813/16777216) :=
  rpow_hi 18 (by norm_num) (33/64) 66 128 (3779813/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt51 : ((-9991180837/10000000000) ≤ Real.cos (815/256) ∧ Real.cos (815/256) ≤ (-2497795209/2500000000)) ∧ ((-209943743/5000000000) ≤ Real.sin (815/256) ∧ Real.sin (815/256) ≤ (-83977497/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp52 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (67/128) 67 128 (3592295/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp53 : (((19:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3675893/16777216) :=
  rpow_hi 19 (by norm_num) (33/64) 66 128 (3675893/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt54 : ((-3645072719/5000000000) ≤ Real.cos (3989/1024) ∧ Real.cos (3989/1024) ≤ (-7290145437/10000000000)) ∧ ((-6844982067/10000000000) ≤ Real.sin (3989/1024) ∧ Real.sin (3989/1024) ≤ (-3422491033/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp55 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (67/128) 67 128 (3497129/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp56 : (((20:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (3579947/16777216) :=
  rpow_hi 20 (by norm_num) (33/64) 66 128 (3579947/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt57 : ((-1386982047/10000000000) ≤ Real.cos (4683/1024) ∧ Real.cos (4683/1024) ≤ (-693491023/5000000000)) ∧ ((-198066939/200000000) ≤ Real.sin (4683/1024) ∧ Real.sin (4683/1024) ≤ (-9903346949/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp58 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-((67/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (67/128) 67 128 (852237/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp59 : (((21:ℕ)):ℝ)^(-((33/64):ℝ)) ≤ (54547/262144) :=
  rpow_hi 21 (by norm_num) (33/64) 66 128 (54547/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt60 : ((-244810419/250000000) ≤ Real.cos (1713/512) ∧ Real.cos (1713/512) ≤ (-9792416759/10000000000)) ∧ ((-253370221/1250000000) ≤ Real.sin (1713/512) ∧ Real.sin (1713/512) ≤ (-2026961767/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt61 : ((-9018480177/10000000000) ≤ Real.cos (5519/2048) ∧ Real.cos (5519/2048) ≤ (-563655011/625000000)) ∧ ((864106829/2000000000) ≤ Real.sin (5519/2048) ∧ Real.sin (5519/2048) ≤ (2160267073/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt62 : ((1793026/1953125) ≤ Real.cos (835/2048) ∧ Real.cos (835/2048) ≤ (9180293121/10000000000)) ∧ ((1982562623/5000000000) ≤ Real.sin (835/2048) ∧ Real.sin (835/2048) ≤ (3965125247/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt63 : ((-2334655949/2500000000) ≤ Real.cos (7183/2048) ∧ Real.cos (7183/2048) ≤ (-1867724759/2000000000)) ∧ ((-3576325713/10000000000) ≤ Real.sin (7183/2048) ∧ Real.sin (7183/2048) ≤ (-223520357/625000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt64 : ((4852926489/5000000000) ≤ Real.cos (6185/1024) ∧ Real.cos (6185/1024) ≤ (9705852979/10000000000)) ∧ ((-2407575119/10000000000) ≤ Real.sin (6185/1024) ∧ Real.sin (6185/1024) ≤ (-1203787559/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt65 : ((-321810579/1000000000) ≤ Real.cos (243/128) ∧ Real.cos (243/128) ≤ (-3218105789/10000000000)) ∧ ((4734020361/5000000000) ≤ Real.sin (243/128) ∧ Real.sin (243/128) ≤ (9468040723/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt66 : ((-4093004947/5000000000) ≤ Real.cos (7687/2048) ∧ Real.cos (7687/2048) ≤ (-8186009893/10000000000)) ∧ ((-5743626209/10000000000) ≤ Real.sin (7687/2048) ∧ Real.sin (7687/2048) ≤ (-179488319/312500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt67 : ((313329847/500000000) ≤ Real.cos (5519/1024) ∧ Real.cos (5519/1024) ≤ (6266596941/10000000000)) ∧ ((-7792930309/10000000000) ≤ Real.sin (5519/1024) ∧ Real.sin (5519/1024) ≤ (-1948232577/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt68 : ((8419958193/10000000000) ≤ Real.cos (1167/2048) ∧ Real.cos (1167/2048) ≤ (4209979097/5000000000)) ∧ ((5394840499/10000000000) ≤ Real.sin (1167/2048) ∧ Real.sin (1167/2048) ≤ (10789681/20000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt69 : ((-3176467249/10000000000) ≤ Real.cos (3879/2048) ∧ Real.cos (3879/2048) ≤ (-198529203/625000000)) ∧ ((237052283/250000000) ≤ Real.sin (3879/2048) ∧ Real.sin (3879/2048) ≤ (9482091321/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt70 : ((-1998475011/2000000000) ≤ Real.cos (3177/1024) ∧ Real.cos (3177/1024) ≤ (-4996187527/5000000000)) ∧ ((78087329/2000000000) ≤ Real.sin (3177/1024) ∧ Real.sin (3177/1024) ≤ (195218323/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt71 : ((-4776988569/10000000000) ≤ Real.cos (8631/2048) ∧ Real.cos (8631/2048) ≤ (-597123571/1250000000)) ∧ ((-2196309123/2500000000) ≤ Real.sin (8631/2048) ∧ Real.sin (8631/2048) ≤ (-8785236491/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt72 : ((5066229763/10000000000) ≤ Real.cos (10739/2048) ∧ Real.cos (10739/2048) ≤ (1266557441/2500000000)) ∧ ((-8621677099/10000000000) ≤ Real.sin (10739/2048) ∧ Real.sin (10739/2048) ≤ (-4310838549/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt73 : ((9967183093/10000000000) ≤ Real.cos (6351/1024) ∧ Real.cos (6351/1024) ≤ (4983591547/5000000000)) ∧ ((-809482043/10000000000) ≤ Real.sin (6351/1024) ∧ Real.sin (6351/1024) ≤ (-404741021/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt74 : ((1371111271/2000000000) ≤ Real.cos (835/1024) ∧ Real.cos (835/1024) ≤ (1713889089/2500000000)) ∧ ((1820050601/2500000000) ≤ Real.sin (835/1024) ∧ Real.sin (835/1024) ≤ (1456040481/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt75 : ((-868091159/10000000000) ≤ Real.cos (3395/2048) ∧ Real.cos (3395/2048) ≤ (-434045579/5000000000)) ∧ ((311320301/312500000) ≤ Real.sin (3395/2048) ∧ Real.sin (3395/2048) ≤ (9962249633/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt76 : ((-1928222453/2500000000) ≤ Real.cos (5021/2048) ∧ Real.cos (5021/2048) ≤ (-7712889811/10000000000)) ∧ ((1591212799/2500000000) ≤ Real.sin (5021/2048) ∧ Real.sin (5021/2048) ≤ (6364851197/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt77 : ((-1247671737/1250000000) ≤ Real.cos (6559/2048) ∧ Real.cos (6559/2048) ≤ (-1996274779/2000000000)) ∧ ((-610061601/10000000000) ≤ Real.sin (6559/2048) ∧ Real.sin (6559/2048) ≤ (-762577/12500000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt78 : ((-715166043/1000000000) ≤ Real.cos (8019/2048) ∧ Real.cos (8019/2048) ≤ (-7151660429/10000000000)) ∧ ((-6989545987/10000000000) ≤ Real.sin (8019/2048) ∧ Real.sin (8019/2048) ≤ (-3494772993/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt79 : ((-1188456997/10000000000) ≤ Real.cos (9407/2048) ∧ Real.cos (9407/2048) ≤ (-297114249/2500000000)) ∧ ((-1241140919/1250000000) ≤ Real.sin (9407/2048) ∧ Real.sin (9407/2048) ≤ (-9929127351/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp80 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 2 (by norm_num) (17/32) 68 128 (11609075/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp81 : (((2:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2918029/4194304) :=
  rpow_hi 2 (by norm_num) (67/128) 67 128 (2918029/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp82 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 3 (by norm_num) (17/32) 68 128 (146241/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp83 : (((3:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4720053/8388608) :=
  rpow_hi 3 (by norm_num) (67/128) 67 128 (4720053/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp84 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 4 (by norm_num) (17/32) 68 128 (2008239/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp85 : (((4:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4060217/8388608) :=
  rpow_hi 4 (by norm_num) (67/128) 67 128 (4060217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp86 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 5 (by norm_num) (17/32) 68 128 (3567483/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp87 : (((5:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (7225251/16777216) :=
  rpow_hi 5 (by norm_num) (67/128) 67 128 (7225251/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp88 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 6 (by norm_num) (17/32) 68 128 (6476299/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp89 : (((6:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6567597/16777216) :=
  rpow_hi 6 (by norm_num) (67/128) 67 128 (6567597/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp90 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 7 (by norm_num) (17/32) 68 128 (5967073/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp91 : (((7:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (6058485/16777216) :=
  rpow_hi 7 (by norm_num) (67/128) 67 128 (6058485/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp92 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 8 (by norm_num) (17/32) 68 128 (5558443/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp93 : (((8:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2824743/8388608) :=
  rpow_hi 8 (by norm_num) (67/128) 67 128 (2824743/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp94 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 9 (by norm_num) (17/32) 68 128 (326331/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp95 : (((9:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (5311703/16777216) :=
  rpow_hi 9 (by norm_num) (67/128) 67 128 (5311703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp96 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 10 (by norm_num) (17/32) 68 128 (2468537/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp97 : (((10:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (628337/2097152) :=
  rpow_hi 10 (by norm_num) (67/128) 67 128 (628337/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp98 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 11 (by norm_num) (17/32) 68 128 (1173329/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp99 : (((11:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (597759/2097152) :=
  rpow_hi 11 (by norm_num) (67/128) 67 128 (597759/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp100 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 12 (by norm_num) (17/32) 68 128 (2240653/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp101 : (((12:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2284579/8388608) :=
  rpow_hi 12 (by norm_num) (67/128) 67 128 (2284579/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp102 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 13 (by norm_num) (17/32) 68 128 (536843/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp103 : (((13:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2190839/8388608) :=
  rpow_hi 13 (by norm_num) (67/128) 67 128 (2190839/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp104 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 14 (by norm_num) (17/32) 68 128 (4128945/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp105 : (((14:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (4214963/16777216) :=
  rpow_hi 14 (by norm_num) (67/128) 67 128 (4214963/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp106 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 15 (by norm_num) (17/32) 68 128 (3980349/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp107 : (((15:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (2032731/8388608) :=
  rpow_hi 15 (by norm_num) (67/128) 67 128 (2032731/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp108 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 16 (by norm_num) (17/32) 68 128 (3846191/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp109 : (((16:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3930417/16777216) :=
  rpow_hi 16 (by norm_num) (67/128) 67 128 (3930417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp110 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 17 (by norm_num) (17/32) 68 128 (3724291/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp111 : (((17:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1903825/8388608) :=
  rpow_hi 17 (by norm_num) (67/128) 67 128 (1903825/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp112 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 18 (by norm_num) (17/32) 68 128 (3612901/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp113 : (((18:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3695417/16777216) :=
  rpow_hi 18 (by norm_num) (67/128) 67 128 (3695417/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp114 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 19 (by norm_num) (17/32) 68 128 (3510603/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp115 : (((19:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (898075/4194304) :=
  rpow_hi 19 (by norm_num) (67/128) 67 128 (898075/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp116 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 20 (by norm_num) (17/32) 68 128 (427029/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp117 : (((20:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (1748567/8388608) :=
  rpow_hi 20 (by norm_num) (67/128) 67 128 (1748567/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp118 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-((17/32):ℝ)) :=
  rpow_lo 21 (by norm_num) (17/32) 68 128 (1664411/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp119 : (((21:ℕ)):ℝ)^(-((67/128):ℝ)) ≤ (3408953/16777216) :=
  rpow_hi 21 (by norm_num) (67/128) 67 128 (3408953/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt120 : ((-9848437829/10000000000) ≤ Real.cos (6791/2048) ∧ Real.cos (6791/2048) ≤ (-2462109457/2500000000)) ∧ ((-86721859/500000000) ≤ Real.sin (6791/2048) ∧ Real.sin (6791/2048) ≤ (-1734437179/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp121 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (69/128) 69 128 (11546379/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp122 : (((2:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1451135/2097152) :=
  rpow_hi 2 (by norm_num) (17/32) 68 128 (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt123 : ((-1760761681/2000000000) ≤ Real.cos (2711/1024) ∧ Real.cos (2711/1024) ≤ (-2200952101/2500000000)) ∧ ((296417131/625000000) ≤ Real.sin (2711/1024) ∧ Real.sin (2711/1024) ≤ (4742674097/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp124 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (69/128) 69 128 (2319859/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp125 : (((3:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (9359429/16777216) :=
  rpow_hi 3 (by norm_num) (17/32) 68 128 (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt126 : ((2350018329/2500000000) ≤ Real.cos (713/2048) ∧ Real.cos (713/2048) ≤ (9400073317/10000000000)) ∧ ((1705771207/5000000000) ≤ Real.sin (713/2048) ∧ Real.sin (713/2048) ≤ (682308483/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp127 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (69/128) 69 128 (7946425/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp128 : (((4:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (8032961/16777216) :=
  rpow_hi 4 (by norm_num) (17/32) 68 128 (8032961/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt129 : ((-4781263587/5000000000) ≤ Real.cos (3521/1024) ∧ Real.cos (3521/1024) ≤ (-9562527173/10000000000)) ∧ ((-2925418613/10000000000) ≤ Real.sin (3521/1024) ∧ Real.sin (3521/1024) ≤ (-731354653/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp130 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (69/128) 69 128 (7045815/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp131 : (((5:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (7134971/16777216) :=
  rpow_hi 5 (by norm_num) (17/32) 68 128 (7134971/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt132 : ((9492963/10000000) ≤ Real.cos (12213/2048) ∧ Real.cos (12213/2048) ≤ (9492963001/10000000000)) ∧ ((-3143827837/10000000000) ≤ Real.sin (12213/2048) ∧ Real.sin (12213/2048) ≤ (-785956959/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp133 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (69/128) 69 128 (3193137/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp134 : (((6:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (404769/1048576) :=
  rpow_hi 6 (by norm_num) (17/32) 68 128 (404769/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt135 : ((-120863423/500000000) ≤ Real.cos (3717/2048) ∧ Real.cos (3717/2048) ≤ (-2417268459/10000000000)) ∧ ((1212930421/1250000000) ≤ Real.sin (3717/2048) ∧ Real.sin (3717/2048) ≤ (9703443369/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp136 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (69/128) 69 128 (5877045/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp137 : (((7:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2983539/8388608) :=
  rpow_hi 7 (by norm_num) (17/32) 68 128 (2983539/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt138 : ((-2166473291/2500000000) ≤ Real.cos (469/128) ∧ Real.cos (469/128) ≤ (-8665893163/10000000000)) ∧ ((-4990220003/10000000000) ≤ Real.sin (469/128) ∧ Real.sin (469/128) ≤ (-2495110001/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp139 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (69/128) 69 128 (683609/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp140 : (((8:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (347403/1048576) :=
  rpow_hi 8 (by norm_num) (17/32) 68 128 (347403/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt141 : ((2752742663/5000000000) ≤ Real.cos (10845/2048) ∧ Real.cos (10845/2048) ≤ (5505485327/10000000000)) ∧ ((-260875987/312500000) ≤ Real.sin (10845/2048) ∧ Real.sin (10845/2048) ≤ (-8348031583/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp142 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (69/128) 69 128 (2566217/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp143 : (((9:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (5221301/16777216) :=
  rpow_hi 9 (by norm_num) (17/32) 68 128 (5221301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt144 : ((222757021/250000000) ≤ Real.cos (965/2048) ∧ Real.cos (965/2048) ≤ (8910280841/10000000000)) ∧ ((4539481837/10000000000) ≤ Real.sin (965/2048) ∧ Real.sin (965/2048) ≤ (2269740919/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp145 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (69/128) 69 128 (151533/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp146 : (((10:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4937079/16777216) :=
  rpow_hi 10 (by norm_num) (17/32) 68 128 (4937079/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt147 : ((-136527269/625000000) ≤ Real.cos (917/512) ∧ Real.cos (917/512) ≤ (-2184436303/10000000000)) ∧ ((1951699137/2000000000) ≤ Real.sin (917/512) ∧ Real.sin (917/512) ≤ (4879247843/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp148 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (69/128) 69 128 (1151553/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp149 : (((11:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4693321/16777216) :=
  rpow_hi 11 (by norm_num) (17/32) 68 128 (4693321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt150 : ((-197886739/200000000) ≤ Real.cos (767/256) ∧ Real.cos (767/256) ≤ (-9894336949/10000000000)) ∧ ((1449860797/10000000000) ≤ Real.sin (767/256) ∧ Real.sin (767/256) ≤ (724930399/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp151 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (69/128) 69 128 (1098787/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp152 : (((12:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4481311/16777216) :=
  rpow_hi 12 (by norm_num) (17/32) 68 128 (4481311/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt153 : ((-713927881/1250000000) ≤ Real.cos (4203/1024) ∧ Real.cos (4203/1024) ≤ (-5711423047/10000000000)) ∧ ((-8208510631/10000000000) ≤ Real.sin (4203/1024) ∧ Real.sin (4203/1024) ≤ (-820851063/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp154 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (69/128) 69 128 (4209539/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp155 : (((13:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (4294749/16777216) :=
  rpow_hi 13 (by norm_num) (17/32) 68 128 (4294749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt156 : ((1015908277/2500000000) ≤ Real.cos (2627/512) ∧ Real.cos (2627/512) ≤ (4063633109/10000000000)) ∧ ((-1827423169/2000000000) ≤ Real.sin (2627/512) ∧ Real.sin (2627/512) ≤ (-2284278961/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp157 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (69/128) 69 128 (252793/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp158 : (((14:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (2064475/8388608) :=
  rpow_hi 14 (by norm_num) (17/32) 68 128 (2064475/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt159 : ((4903526069/5000000000) ≤ Real.cos (12465/2048) ∧ Real.cos (12465/2048) ≤ (9807052139/10000000000)) ∧ ((-195492413/1000000000) ≤ Real.sin (12465/2048) ∧ Real.sin (12465/2048) ≤ (-1954924129/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp160 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (69/128) 69 128 (3897023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp161 : (((15:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1990177/8388608) :=
  rpow_hi 15 (by norm_num) (17/32) 68 128 (1990177/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt162 : ((3834571521/5000000000) ≤ Real.cos (1427/2048) ∧ Real.cos (1427/2048) ≤ (7669143043/10000000000)) ∧ ((6417495227/10000000000) ≤ Real.sin (1427/2048) ∧ Real.sin (1427/2048) ≤ (1604373807/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp163 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (69/128) 69 128 (3763775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp164 : (((16:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (961549/4194304) :=
  rpow_hi 16 (by norm_num) (17/32) 68 128 (961549/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt165 : ((34656573/1000000000) ≤ Real.cos (1573/1024) ∧ Real.cos (1573/1024) ≤ (346565731/10000000000)) ∧ ((1998798561/2000000000) ≤ Real.sin (1573/1024) ∧ Real.sin (1573/1024) ≤ (4996996403/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp166 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (69/128) 69 128 (3642761/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp167 : (((17:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (465537/2097152) :=
  rpow_hi 17 (by norm_num) (17/32) 68 128 (465537/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt168 : ((-1373965431/2000000000) ≤ Real.cos (149/64) ∧ Real.cos (149/64) ≤ (-3434913577/5000000000)) ∧ ((3633368783/5000000000) ≤ Real.sin (149/64) ∧ Real.sin (149/64) ≤ (7266737567/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp169 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (69/128) 69 128 (441529/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp170 : (((18:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1806453/8388608) :=
  rpow_hi 18 (by norm_num) (17/32) 68 128 (1806453/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt171 : ((-498946313/500000000) ≤ Real.cos (6301/2048) ∧ Real.cos (6301/2048) ≤ (-9978926259/10000000000)) ∧ ((129773757/2000000000) ≤ Real.sin (6301/2048) ∧ Real.sin (6301/2048) ≤ (324434393/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp172 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (69/128) 69 128 (3430769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp173 : (((19:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (219413/1048576) :=
  rpow_hi 19 (by norm_num) (17/32) 68 128 (219413/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt174 : ((-3993945041/5000000000) ≤ Real.cos (1939/512) ∧ Real.cos (1939/512) ≤ (-7987890081/10000000000)) ∧ ((-3008056351/5000000000) ≤ Real.sin (1939/512) ∧ Real.sin (1939/512) ≤ (-6016112701/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp175 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 20 (by norm_num) (69/128) 69 128 (3337207/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp176 : (((20:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3416237/16777216) :=
  rpow_hi 20 (by norm_num) (17/32) 68 128 (3416237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt177 : ((-1236955057/5000000000) ≤ Real.cos (9139/2048) ∧ Real.cos (9139/2048) ≤ (-2473910113/10000000000)) ∧ ((-4844578639/5000000000) ≤ Real.sin (9139/2048) ∧ Real.sin (9139/2048) ≤ (-9689157277/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp178 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 21 (by norm_num) (69/128) 69 128 (3250579/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp179 : (((21:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3328827/16777216) :=
  rpow_hi 21 (by norm_num) (17/32) 68 128 (3328827/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp180 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 2 (by norm_num) (35/64) 70 128 (5742011/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp181 : (((2:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (721649/1048576) :=
  rpow_hi 2 (by norm_num) (69/128) 69 128 (721649/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp182 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 3 (by norm_num) (35/64) 70 128 (9200133/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp183 : (((3:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (9279441/16777216) :=
  rpow_hi 3 (by norm_num) (69/128) 69 128 (9279441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp184 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 4 (by norm_num) (35/64) 70 128 (3930413/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp185 : (((4:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3973215/8388608) :=
  rpow_hi 4 (by norm_num) (69/128) 69 128 (3973215/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp186 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 5 (by norm_num) (35/64) 70 128 (6957777/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp187 : (((5:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1761455/4194304) :=
  rpow_hi 5 (by norm_num) (69/128) 69 128 (1761455/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp188 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 6 (by norm_num) (35/64) 70 128 (6297501/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp189 : (((6:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (6386279/16777216) :=
  rpow_hi 6 (by norm_num) (69/128) 69 128 (6386279/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp190 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 7 (by norm_num) (35/64) 70 128 (723547/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp191 : (((7:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (2938525/8388608) :=
  rpow_hi 7 (by norm_num) (69/128) 69 128 (2938525/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp192 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 8 (by norm_num) (35/64) 70 128 (672593/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp193 : (((8:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5468877/16777216) :=
  rpow_hi 8 (by norm_num) (69/128) 69 128 (5468877/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp194 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 9 (by norm_num) (35/64) 70 128 (5045083/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp195 : (((9:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (5132439/16777216) :=
  rpow_hi 9 (by norm_num) (69/128) 69 128 (5132439/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp196 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 10 (by norm_num) (35/64) 70 128 (2381303/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp197 : (((10:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4849061/16777216) :=
  rpow_hi 10 (by norm_num) (69/128) 69 128 (4849061/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp198 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 11 (by norm_num) (35/64) 70 128 (1130181/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp199 : (((11:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4606217/16777216) :=
  rpow_hi 11 (by norm_num) (69/128) 69 128 (4606217/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp200 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 12 (by norm_num) (35/64) 70 128 (2155323/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp201 : (((12:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4395153/16777216) :=
  rpow_hi 12 (by norm_num) (69/128) 69 128 (4395153/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp202 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 13 (by norm_num) (35/64) 70 128 (4126025/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp203 : (((13:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (526193/2097152) :=
  rpow_hi 13 (by norm_num) (69/128) 69 128 (526193/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp204 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 14 (by norm_num) (35/64) 70 128 (3962149/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp205 : (((14:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (4044693/16777216) :=
  rpow_hi 14 (by norm_num) (69/128) 69 128 (4044693/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp206 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 15 (by norm_num) (35/64) 70 128 (3815441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp207 : (((15:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (974257/4194304) :=
  rpow_hi 15 (by norm_num) (69/128) 69 128 (974257/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp208 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 16 (by norm_num) (35/64) 70 128 (3683125/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp209 : (((16:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (940945/4194304) :=
  rpow_hi 16 (by norm_num) (69/128) 69 128 (940945/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp210 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 17 (by norm_num) (35/64) 70 128 (3563017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp211 : (((17:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1821383/8388608) :=
  rpow_hi 17 (by norm_num) (69/128) 69 128 (1821383/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp212 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 18 (by norm_num) (35/64) 70 128 (3453365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp213 : (((18:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3532237/16777216) :=
  rpow_hi 18 (by norm_num) (69/128) 69 128 (3532237/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp214 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 19 (by norm_num) (35/64) 70 128 (1676375/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp215 : (((19:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1715387/8388608) :=
  rpow_hi 19 (by norm_num) (69/128) 69 128 (1715387/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp216 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 20 (by norm_num) (35/64) 70 128 (3260009/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp217 : (((20:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (834303/4194304) :=
  rpow_hi 20 (by norm_num) (69/128) 69 128 (834303/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp218 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 21 (by norm_num) (35/64) 70 128 (3174175/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp219 : (((21:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (406323/2097152) :=
  rpow_hi 21 (by norm_num) (69/128) 69 128 (406323/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt220 : ((-9832813567/10000000000) ≤ Real.cos (6809/2048) ∧ Real.cos (6809/2048) ≤ (-4916406783/5000000000)) ∧ ((-1820927611/10000000000) ≤ Real.sin (6809/2048) ∧ Real.sin (6809/2048) ≤ (-182092761/1000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt221 : ((-2218083539/2500000000) ≤ Real.cos (1363/512) ∧ Real.cos (1363/512) ≤ (-1774466831/2000000000)) ∧ ((2306603923/5000000000) ≤ Real.sin (1363/512) ∧ Real.sin (1363/512) ≤ (4613207847/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt222 : ((9335158779/10000000000) ≤ Real.cos (751/2048) ∧ Real.cos (751/2048) ≤ (466757939/500000000)) ∧ ((358536059/1000000000) ≤ Real.sin (751/2048) ∧ Real.sin (751/2048) ≤ (3585360591/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt223 : ((-1187184297/1250000000) ≤ Real.cos (3543/1024) ∧ Real.cos (3543/1024) ≤ (-15195959/16000000)) ∧ ((-3130172599/10000000000) ≤ Real.sin (3543/1024) ∧ Real.sin (3543/1024) ≤ (-1565086299/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt224 : ((9564032519/10000000000) ≤ Real.cos (12261/2048) ∧ Real.cos (12261/2048) ≤ (239100813/250000000)) ∧ ((-2920493447/10000000000) ≤ Real.sin (12261/2048) ∧ Real.sin (12261/2048) ≤ (-1460246723/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt225 : ((-1333772767/5000000000) ≤ Real.cos (1885/1024) ∧ Real.cos (1885/1024) ≤ (-2667545533/10000000000)) ∧ ((9637644983/10000000000) ≤ Real.sin (1885/1024) ∧ Real.sin (1885/1024) ≤ (1204705623/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt226 : ((-8526219381/10000000000) ≤ Real.cos (945/256) ∧ Real.cos (945/256) ≤ (-426310969/500000000)) ∧ ((-5225283063/10000000000) ≤ Real.sin (945/256) ∧ Real.sin (945/256) ≤ (-2612641531/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt227 : ((5743662673/10000000000) ≤ Real.cos (1363/256) ∧ Real.cos (1363/256) ≤ (2871831337/5000000000)) ∧ ((-8185984309/10000000000) ≤ Real.sin (1363/256) ∧ Real.sin (1363/256) ≤ (-2046496077/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt228 : ((876879337/1000000000) ≤ Real.cos (1027/2048) ∧ Real.cos (1027/2048) ≤ (8768793371/10000000000)) ∧ ((4807105451/10000000000) ≤ Real.sin (1027/2048) ∧ Real.sin (1027/2048) ≤ (1201776363/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt229 : ((-2493002071/10000000000) ≤ Real.cos (3733/2048) ∧ Real.cos (3733/2048) ≤ (-249300207/1000000000)) ∧ ((4842131263/5000000000) ≤ Real.sin (3733/2048) ∧ Real.sin (3733/2048) ≤ (9684262527/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt230 : ((-993646617/1000000000) ≤ Real.cos (6203/2048) ∧ Real.cos (6203/2048) ≤ (-9936466169/10000000000)) ∧ ((22509021/200000000) ≤ Real.sin (6203/2048) ∧ Real.sin (6203/2048) ≤ (1125451051/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt231 : ((-5431677857/10000000000) ≤ Real.cos (8475/2048) ∧ Real.cos (8475/2048) ≤ (-169739933/312500000)) ∧ ((-8396241759/10000000000) ≤ Real.sin (8475/2048) ∧ Real.sin (8475/2048) ≤ (-4198120879/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt232 : ((547236647/1250000000) ≤ Real.cos (10579/2048) ∧ Real.cos (10579/2048) ≤ (4377893177/10000000000)) ∧ ((-280961747/312500000) ≤ Real.sin (10579/2048) ∧ Real.sin (10579/2048) ≤ (-8990775903/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt233 : ((9870490307/10000000000) ≤ Real.cos (6269/1024) ∧ Real.cos (6269/1024) ≤ (2467622577/2500000000)) ∧ ((-802094303/5000000000) ≤ Real.sin (6269/1024) ∧ Real.sin (6269/1024) ≤ (-320837721/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt234 : ((7429037887/10000000000) ≤ Real.cos (751/1024) ∧ Real.cos (751/1024) ≤ (116078717/156250000)) ∧ ((3346991039/5000000000) ≤ Real.sin (751/1024) ∧ Real.sin (751/1024) ≤ (6693982079/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt235 : ((-14670689/5000000000) ≤ Real.cos (3223/2048) ∧ Real.cos (3223/2048) ≤ (-29341377/10000000000)) ∧ ((4999978477/5000000000) ≤ Real.sin (3223/2048) ∧ Real.sin (3223/2048) ≤ (1999991391/2000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt236 : ((-1785384723/2500000000) ≤ Real.cos (2423/1024) ∧ Real.cos (2423/1024) ≤ (-7141538891/10000000000)) ∧ ((6999887303/10000000000) ≤ Real.sin (2423/1024) ∧ Real.sin (2423/1024) ≤ (874985913/1250000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt237 : ((-9996526407/10000000000) ≤ Real.cos (1595/512) ∧ Real.cos (1595/512) ≤ (-4998263203/5000000000)) ∧ ((52710453/2000000000) ≤ Real.sin (1595/512) ∧ Real.sin (1595/512) ≤ (131776133/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt238 : ((-7743763383/10000000000) ≤ Real.cos (7837/2048) ∧ Real.cos (7837/2048) ≤ (-3871881691/5000000000)) ∧ ((-1265450571/2000000000) ≤ Real.sin (7837/2048) ∧ Real.sin (7837/2048) ≤ (-3163626427/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt239 : ((-519827603/2500000000) ≤ Real.cos (4611/1024) ∧ Real.cos (4611/1024) ≤ (-2079310411/10000000000)) ∧ ((-78251479/80000000) ≤ Real.sin (4611/1024) ∧ Real.sin (4611/1024) ≤ (-4890717437/5000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt240 : ((52684457/125000000) ≤ Real.cos (5271/1024) ∧ Real.cos (5271/1024) ≤ (4214756561/10000000000)) ∧ ((-1813679433/2000000000) ≤ Real.sin (5271/1024) ∧ Real.sin (5271/1024) ≤ (-2267099291/2500000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp241 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 22 (by norm_num) (69/128) 69 128 (3170077/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp242 : (((22:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3247567/16777216) :=
  rpow_hi 22 (by norm_num) (17/32) 68 128 (3247567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt243 : ((2170152107/2500000000) ≤ Real.cos (2951/512) ∧ Real.cos (2951/512) ≤ (8680608429/10000000000)) ∧ ((-2482289131/5000000000) ≤ Real.sin (2951/512) ∧ Real.sin (2951/512) ≤ (-4964578261/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp244 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 23 (by norm_num) (69/128) 69 128 (1547509/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp245 : (((23:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (3171775/16777216) :=
  rpow_hi 23 (by norm_num) (17/32) 68 128 (3171775/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem pt246 : ((155863921/156250000) ≤ Real.cos (9/128) ∧ Real.cos (9/128) ≤ (1995058189/2000000000)) ∧ ((351272893/5000000000) ≤ Real.sin (9/128) ∧ Real.sin (9/128) ≤ (702545787/10000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem rp247 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-((69/128):ℝ)) :=
  rpow_lo 24 (by norm_num) (69/128) 69 128 (3024819/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp248 : (((24:ℕ)):ℝ)^(-((17/32):ℝ)) ≤ (1550433/8388608) :=
  rpow_hi 24 (by norm_num) (17/32) 68 128 (1550433/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp249 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 22 (by norm_num) (35/64) 70 128 (3094441/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp250 : (((22:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (1585041/8388608) :=
  rpow_hi 22 (by norm_num) (69/128) 69 128 (1585041/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp251 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 23 (by norm_num) (35/64) 70 128 (3020123/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp252 : (((23:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (3095023/16777216) :=
  rpow_hi 23 (by norm_num) (69/128) 69 128 (3095023/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp253 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-((35/64):ℝ)) :=
  rpow_lo 24 (by norm_num) (35/64) 70 128 (1475321/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp254 : (((24:ℕ)):ℝ)^(-((69/128):ℝ)) ≤ (378103/2097152) :=
  rpow_hi 24 (by norm_num) (69/128) 69 128 (378103/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp255 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 2 (by norm_num) (71/128) 71 128 (5711001/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp256 : (((2:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (11484027/16777216) :=
  rpow_hi 2 (by norm_num) (35/64) 70 128 (11484027/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp257 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 3 (by norm_num) (71/128) 71 128 (9121507/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp258 : (((3:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4600069/8388608) :=
  rpow_hi 3 (by norm_num) (35/64) 70 128 (4600069/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp259 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 4 (by norm_num) (71/128) 71 128 (3888075/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp260 : (((4:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (7860831/16777216) :=
  rpow_hi 4 (by norm_num) (35/64) 70 128 (7860831/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp261 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 5 (by norm_num) (71/128) 71 128 (858855/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp262 : (((5:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3478891/8388608) :=
  rpow_hi 5 (by norm_num) (35/64) 70 128 (3478891/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp263 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 6 (by norm_num) (71/128) 71 128 (3104981/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp264 : (((6:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3148753/8388608) :=
  rpow_hi 6 (by norm_num) (35/64) 70 128 (3148753/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp265 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 7 (by norm_num) (71/128) 71 128 (1425261/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp266 : (((7:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5788381/16777216) :=
  rpow_hi 7 (by norm_num) (35/64) 70 128 (5788381/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp267 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 8 (by norm_num) (71/128) 71 128 (5294037/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp268 : (((8:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (5380749/16777216) :=
  rpow_hi 8 (by norm_num) (35/64) 70 128 (5380749/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp269 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 9 (by norm_num) (71/128) 71 128 (4959219/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp270 : (((9:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (157659/524288) :=
  rpow_hi 9 (by norm_num) (35/64) 70 128 (157659/524288) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp271 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 10 (by norm_num) (71/128) 71 128 (2338849/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp272 : (((10:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4762611/16777216) :=
  rpow_hi 10 (by norm_num) (35/64) 70 128 (4762611/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp273 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 11 (by norm_num) (71/128) 71 128 (4436823/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp274 : (((11:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4520729/16777216) :=
  rpow_hi 11 (by norm_num) (35/64) 70 128 (4520729/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp275 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 12 (by norm_num) (71/128) 71 128 (4227769/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp276 : (((12:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (4310651/16777216) :=
  rpow_hi 12 (by norm_num) (35/64) 70 128 (4310651/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp277 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 13 (by norm_num) (71/128) 71 128 (505521/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp278 : (((13:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (2063015/8388608) :=
  rpow_hi 13 (by norm_num) (35/64) 70 128 (2063015/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp279 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 14 (by norm_num) (71/128) 71 128 (242581/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp280 : (((14:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1981077/8388608) :=
  rpow_hi 14 (by norm_num) (35/64) 70 128 (1981077/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp281 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 15 (by norm_num) (71/128) 71 128 (3735567/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp282 : (((15:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1907723/8388608) :=
  rpow_hi 15 (by norm_num) (35/64) 70 128 (1907723/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp283 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 16 (by norm_num) (71/128) 71 128 (3604203/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp284 : (((16:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1841565/8388608) :=
  rpow_hi 16 (by norm_num) (35/64) 70 128 (1841565/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp285 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 17 (by norm_num) (71/128) 71 128 (3485017/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp286 : (((17:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1781511/8388608) :=
  rpow_hi 17 (by norm_num) (35/64) 70 128 (1781511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp287 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 18 (by norm_num) (71/128) 71 128 (1688129/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp288 : (((18:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (1726685/8388608) :=
  rpow_hi 18 (by norm_num) (35/64) 70 128 (1726685/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp289 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-((71/128):ℝ)) :=
  rpow_lo 19 (by norm_num) (71/128) 71 128 (1638253/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp290 : (((19:ℕ)):ℝ)^(-((35/64):ℝ)) ≤ (3352755/16777216) :=
  rpow_hi 19 (by norm_num) (35/64) 70 128 (3352755/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp291 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 2 (by norm_num) (9/16) 72 128 (2840079/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp292 : (((2:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (11422007/16777216) :=
  rpow_hi 2 (by norm_num) (71/128) 71 128 (11422007/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp293 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 3 (by norm_num) (9/16) 72 128 (9043553/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp294 : (((3:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1140189/2097152) :=
  rpow_hi 3 (by norm_num) (71/128) 71 128 (1140189/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp295 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 4 (by norm_num) (9/16) 72 128 (7692385/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp296 : (((4:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (7776155/16777216) :=
  rpow_hi 4 (by norm_num) (71/128) 71 128 (7776155/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp297 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 5 (by norm_num) (9/16) 72 128 (1696247/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp298 : (((5:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6870845/16777216) :=
  rpow_hi 5 (by norm_num) (71/128) 71 128 (6870845/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp299 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 6 (by norm_num) (9/16) 72 128 (765455/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp300 : (((6:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (6209967/16777216) :=
  rpow_hi 6 (by norm_num) (71/128) 71 128 (6209967/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp301 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 7 (by norm_num) (9/16) 72 128 (2807515/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp302 : (((7:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (5701049/16777216) :=
  rpow_hi 7 (by norm_num) (71/128) 71 128 (5701049/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp303 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 8 (by norm_num) (9/16) 72 128 (5208727/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp304 : (((8:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2647021/8388608) :=
  rpow_hi 8 (by norm_num) (71/128) 71 128 (2647021/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp305 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 9 (by norm_num) (9/16) 72 128 (76169/262144) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp306 : (((9:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (619903/2097152) :=
  rpow_hi 9 (by norm_num) (71/128) 71 128 (619903/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp307 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 10 (by norm_num) (9/16) 72 128 (4594303/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp308 : (((10:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4677703/16777216) :=
  rpow_hi 10 (by norm_num) (71/128) 71 128 (4677703/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp309 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 11 (by norm_num) (9/16) 72 128 (272155/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp310 : (((11:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1109207/4194304) :=
  rpow_hi 11 (by norm_num) (71/128) 71 128 (1109207/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp311 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 12 (by norm_num) (9/16) 72 128 (2073243/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp312 : (((12:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (2113887/8388608) :=
  rpow_hi 12 (by norm_num) (71/128) 71 128 (2113887/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp313 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 13 (by norm_num) (9/16) 72 128 (3963935/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp314 : (((13:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (4044173/16777216) :=
  rpow_hi 13 (by norm_num) (71/128) 71 128 (4044173/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp315 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 14 (by norm_num) (9/16) 72 128 (950523/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp316 : (((14:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3881301/16777216) :=
  rpow_hi 14 (by norm_num) (71/128) 71 128 (3881301/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp317 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 15 (by norm_num) (9/16) 72 128 (3657365/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp318 : (((15:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (933893/4194304) :=
  rpow_hi 15 (by norm_num) (71/128) 71 128 (933893/4194304) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp319 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 16 (by norm_num) (9/16) 72 128 (3526973/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp320 : (((16:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (225263/1048576) :=
  rpow_hi 16 (by norm_num) (71/128) 71 128 (225263/1048576) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp321 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 17 (by norm_num) (9/16) 72 128 (1704363/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp322 : (((17:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (1742511/8388608) :=
  rpow_hi 17 (by norm_num) (71/128) 71 128 (1742511/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp323 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 18 (by norm_num) (9/16) 72 128 (3300873/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp324 : (((18:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3376263/16777216) :=
  rpow_hi 18 (by norm_num) (71/128) 71 128 (3376263/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp325 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-((9/16):ℝ)) :=
  rpow_lo 19 (by norm_num) (9/16) 72 128 (3201995/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem rp326 : (((19:ℕ)):ℝ)^(-((71/128):ℝ)) ≤ (3276511/16777216) :=
  rpow_hi 19 (by norm_num) (71/128) 71 128 (3276511/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile0 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (56885/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (56885/4096) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3942967736620304209/409600000000000000) := imul_nn (9852740598056104503/1024000000000000000) (3942967736620304209/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1750303/524288) (1752801/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3421/1024) (1249/524288) (by norm_num) hx2
  have hc2r : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898727311/5000000000) := cos_encl2 _ (3421/1024) (isub (-2451728021/2500000000) (-4898727311/5000000000) (imul_py (-9802197261/10000000000) (-1960433889/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4714823/10000000000) (4714823/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977883039/5000000000) := sin_encl2 _ (3421/1024) (iadd (-250309353/1250000000) (-977883039/5000000000) (imul_py (-98956163/500000000) (-989558821/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-5837891/2500000000) (5837891/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4898727311/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-977883039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6859837039/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6816207043/10000000000) := imul_px (-6859837039/10000000000) (-6816207043/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1400711137/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-340162497/2500000000) := imul_px (-1400711137/10000000000) (-340162497/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3140162961/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3183792957/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1400711137/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-340162497/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12498912008187201623/819200000000000000) := imul_nn (15616224377259601681/1024000000000000000) (12498912008187201623/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2814217/1048576) (2821879/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (43/16) (3831/1048576) (by norm_num) hx3
  have hc3r : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8970507963/10000000000) := cos_encl2 _ (43/16) (isub (-4501310059/5000000000) (-8970507963/10000000000) (imul_py (-898659403/1000000000) (-8986534051/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2003261/1250000000) (2003261/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4419303749/10000000000) := sin_encl2 _ (43/16) (iadd (1088402239/2500000000) (4419303749/10000000000) (imul_nn (2193220857/5000000000) (4386470991/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-16416379/5000000000) (16416379/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8970507963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4419303749/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5109205807/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2523735201/5000000000) := imul_px (-5109205807/10000000000) (-2523735201/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (489932397/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2508062329/10000000000) := imul_nn (489932397/2000000000) (2508062329/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-984521423/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-372735489/2000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (16389857/156250000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1147412341/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (788593547323555703/40960000000000000) := imul_nn (19705481196125428491/1024000000000000000) (788593547323555703/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (412777/1048576) (422807/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (51/128) (5015/1048576) (by norm_num) hx4
  have hc4r : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2308809781/2500000000) := cos_encl2 _ (51/128) (isub (367920887/400000000) (2308809781/2500000000) (imul_nn (9216577943/10000000000) (2304170839/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2319471/1250000000) (2319471/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (784773503/2000000000) := sin_encl2 _ (51/128) (iadd (1917831153/5000000000) (784773503/2000000000) (imul_nn (3879742723/10000000000) (1939893549/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-44080417/10000000000) (44080417/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2308809781/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (784773503/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4451983333/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4518674913/10000000000) := imul_nn (4451983333/10000000000) (4518674913/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1856519187/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (383978833/2000000000) := imul_nn (1856519187/10000000000) (383978833/2000000000) hp4 hs4 (by norm_num)
  have hS4 : (2482940487/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (663749367/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (581094007/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (1533653253/5000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1831057512977288123/81920000000000000) := imul_nn (45754710412562504643/2048000000000000000) (1831057512977288123/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3672671/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3581/1024) (5727/1048576) (by norm_num) hx5
  have hc5r : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4677827459/5000000000) := cos_encl2 _ (3581/1024) (isub (-9393812301/10000000000) (-4677827459/5000000000) (imul_py (-9374803523/10000000000) (-585916481/625000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-9504389/5000000000) (9504389/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3429127799/10000000000) := sin_encl2 _ (3581/1024) (iadd (-706316861/2000000000) (-3429127799/10000000000) (imul_py (-435047751/1250000000) (-217520631/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-51202297/10000000000) (51202297/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4677827459/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3429127799/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4096713831/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-805817941/2000000000) := imul_px (-4096713831/10000000000) (-805817941/2000000000) hp5 hc5 (by norm_num)
  have hi5 : (-385037773/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-738391039/5000000000) := imul_px (-385037773/2500000000) (-738391039/5000000000) hp5 hs5 (by norm_num)
  have hS5 : (-50430417/312500000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1374092237/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1365318943/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (397631107/2500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4076969496283541453/163840000000000000) := imul_nn (50937929950657822909/2048000000000000000) (4076969496283541453/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6314887/1048576) (6327417/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6173/1024) (6265/1048576) (by norm_num) hx6
  have hc6r : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9692036691/10000000000) := cos_encl2 _ (6173/1024) (isub (2415434353/2500000000) (9692036691/10000000000) (imul_nn (9676800689/10000000000) (4838486707/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-15063277/10000000000) (15063277/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463284979/10000000000) := sin_encl2 _ (6173/1024) (iadd (-1289482677/5000000000) (-2463284979/10000000000) (imul_py (-2521147667/10000000000) (-1260551333/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-57817687/10000000000) (57817687/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9692036691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2463284979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3782173951/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3847520921/10000000000) := imul_nn (3782173951/10000000000) (3847520921/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-255947833/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-192855009/2000000000) := imul_px (-255947833/2500000000) (-192855009/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (2168400607/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (618357171/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (341527611/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (626249383/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5534654941453108227/204800000000000000) := imul_nn (55320279627466940591/2048000000000000000) (5534654941453108227/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (992149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1931/1024) (3477/524288) (by norm_num) hx7
  have hc7r : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3034525319/10000000000) := cos_encl2 _ (1931/1024) (isub (-790176617/2500000000) (-3034525319/10000000000) (imul_py (-1548824977/5000000000) (-3097581833/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-31528257/5000000000) (31528257/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4764337331/5000000000) := sin_encl2 _ (1931/1024) (iadd (4743689631/5000000000) (4764337331/5000000000) (imul_nn (594245151/625000000) (2377032877/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-10271577/5000000000) (10271577/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3034525319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4764337331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-289714807/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-219161641/2000000000) := imul_px (-289714807/2500000000) (-219161641/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3426021189/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (698729393/2000000000) := imul_nn (3426021189/10000000000) (698729393/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (1009541379/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1377620479/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (1177359/3125000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1029974087/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23657806419701631079/819200000000000000) := imul_nn (59116443588389476529/2048000000000000000) (23657806419701631079/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1964395/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7659/2048) (3691/524288) (by norm_num) hx8
  have hc8r : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8223920143/10000000000) := cos_encl2 _ (7659/2048) (isub (-8303412139/10000000000) (-8223920143/10000000000) (imul_py (-4131884267/5000000000) (-2065890937/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-7928721/2000000000) (7928721/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2786429063/5000000000) := sin_encl2 _ (7659/2048) (iadd (-5689351929/10000000000) (-2786429063/5000000000) (imul_py (-5631174801/10000000000) (-2815517627/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7272141/1250000000) (7272141/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8223920143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2786429063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-44403893/156250000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2769284283/10000000000) := imul_px (-44403893/156250000) (-2769284283/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1947185047/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-938289049/5000000000) := imul_px (-1947185047/10000000000) (-938289049/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1832307773/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-347915951/2500000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1820363753/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (8973273/40000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (24997824016364311847/819200000000000000) := imul_nn (15616224377266197209/512000000000000000) (24997824016364311847/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5643757/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (43/8) (7661/1048576) (by norm_num) hx9
  have hc9r : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1552343727/2500000000) := cos_encl2 _ (43/8) (isub (3047004901/5000000000) (1552343727/2500000000) (imul_nn (307580513/500000000) (123035489/200000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-28800229/5000000000) (28800229/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244960341/312500000) := sin_encl2 _ (43/8) (iadd (-7928832277/10000000000) (-244960341/312500000) (imul_py (-1970971701/2500000000) (-1576735277/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-44945473/10000000000) (44945473/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1552343727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-244960341/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (964687457/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (999969629/5000000000) := imul_nn (964687457/5000000000) (999969629/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1276874337/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-620439221/2500000000) := imul_px (-1276874337/5000000000) (-620439221/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (97067141/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (304137727/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-733384921/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-119219317/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13098255301501704813/409600000000000000) := imul_nn (6546019160870112419/204800000000000000) (13098255301501704813/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (573627/1048576) (589637/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (71/128) (8005/1048576) (by norm_num) hx10
  have hc10r : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8540858119/10000000000) := cos_encl2 _ (71/128) (isub (8460195541/10000000000) (8540858119/10000000000) (imul_nn (4250201487/5000000000) (4250325343/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-40207433/10000000000) (40207433/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5331672159/10000000000) := sin_encl2 _ (71/128) (iadd (650215997/1250000000) (5331672159/10000000000) (imul_nn (5266623329/10000000000) (2633388403/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-64895353/10000000000) (64895353/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8540858119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5331672159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (1267397069/5000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (1302706923/5000000000) := imul_nn (1267397069/5000000000) (1302706923/5000000000) hp10 hc10 (by norm_num)
  have hi10 : (1558511209/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1626442247/10000000000) := imul_nn (1558511209/10000000000) (1626442247/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2631861279/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (32136893/100000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (51570393/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1388003613/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27280854518637215151/819200000000000000) := imul_nn (34084882355179125593/1024000000000000000) (27280854518637215151/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960789/1048576) (1977515/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1923/1024) (8363/1048576) (by norm_num) hx11
  have hc11r : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14735771/50000000) := cos_encl2 _ (1923/1024) (isub (-774824361/2500000000) (-14735771/50000000) (imul_py (-30232739/100000000) (-188948609/625000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-9502943/1250000000) (9502943/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9556153847/10000000000) := sin_encl2 _ (1923/1024) (iadd (2376906491/2500000000) (9556153847/10000000000) (imul_nn (4765869161/5000000000) (9532041489/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-12056179/5000000000) (12056179/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-14735771/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9556153847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-900109589/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-210009349/2500000000) := imul_px (-900109589/10000000000) (-210009349/2500000000) hp11 hc11 (by norm_num)
  have hi11 : (2709991/10000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (555066809/2000000000) := imul_nn (2709991/10000000) (555066809/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (173175169/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (37088311/156250000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (441889661/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2081668829/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28270782954648235661/819200000000000000) := imul_nn (70643411146796414027/2048000000000000000) (28270782954648235661/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227057/1048576) (3244623/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (395/128) (8783/1048576) (by norm_num) hx12
  have hc12r : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2494876731/2500000000) := cos_encl2 _ (395/128) (isub (-1997835171/2000000000) (-2494876731/2500000000) (imul_py (-9984516517/10000000000) (-4992083131/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-2329669/5000000000) (2329669/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (319947893/5000000000) := sin_encl2 _ (395/128) (iadd (472613223/10000000000) (319947893/5000000000) (imul_nn (556244747/10000000000) (278132131/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20907881/2500000000) (20907881/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2494876731/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (319947893/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-693453003/2500000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1358923137/5000000000) := imul_px (-693453003/2500000000) (-1358923137/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (6435639/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (88843697/5000000000) := imul_nn (6435639/500000000) (88843697/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-521030161/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-34419437/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (915957517/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1085256263/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2918142883985006611/81920000000000000) := imul_nn (72918945283247368971/2048000000000000000) (2918142883985006611/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2196027/524288) (2205125/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2149/512) (4549/524288) (by norm_num) hx13
  have hc13r : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4850730641/10000000000) := cos_encl2 _ (2149/512) (isub (-2500963967/5000000000) (-4850730641/10000000000) (imul_py (-2463211003/5000000000) (-4926236569/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-9438241/1250000000) (9438241/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8659247779/10000000000) := sin_encl2 _ (2149/512) (iadd (-8745063833/10000000000) (-8659247779/10000000000) (imul_py (-8702319589/10000000000) (-8701992023/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-10686061/2500000000) (10686061/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4850730641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8659247779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-266557319/2000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-316713981/2500000000) := imul_px (-266557319/2000000000) (-316713981/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2330162289/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1130759483/5000000000) := imul_px (-2330162289/10000000000) (-1130759483/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2374846917/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-805525147/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1333667779/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1039753043/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3753069404880370163/102400000000000000) := imul_nn (937822010295068791/25600000000000000) (3753069404880370163/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5489697/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (669/128) (9249/1048576) (by norm_num) hx14
  have hc14r : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497477177/5000000000) := cos_encl2 _ (669/128) (isub (2420581173/5000000000) (2497477177/5000000000) (imul_nn (4917962689/10000000000) (4918154011/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-76800343/10000000000) (76800343/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8663275499/10000000000) := sin_encl2 _ (669/128) (iadd (-8750375699/10000000000) (-8663275499/10000000000) (imul_py (-1741398991/2000000000) (-8706656243/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-5422593/1250000000) (5422593/1250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2497477177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8663275499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (1216250417/10000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (32025769/250000000) := imul_nn (1216250417/10000000000) (32025769/250000000) hp14 hc14 (by norm_num)
  have hi14 : (-1122082369/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-217648401/1000000000) := imul_px (-1122082369/5000000000) (-217648401/1000000000) hp14 hs14 (by norm_num)
  have hS14 : (-2317193/20000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-165009767/5000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-910496959/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-24244481/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120349559132617243/3200000000000000) := imul_nn (76987159167108033259/2048000000000000000) (120349559132617243/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6494549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6333/1024) (9557/1048576) (by norm_num) hx15
  have hc15r : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (249009707/250000000) := cos_encl2 _ (6333/1024) (isub (9942028003/10000000000) (249009707/250000000) (imul_nn (398040059/400000000) (1243926851/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-280421/312500000) (280421/312500000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-893811621/10000000000) := sin_encl2 _ (6333/1024) (iadd (-107525219/1000000000) (-893811621/10000000000) (imul_py (-984552353/10000000000) (-492255729/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-90699837/10000000000) (90699837/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (249009707/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-893811621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1204576711/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (123260667/500000000) := imul_nn (1204576711/5000000000) (123260667/500000000) hp15 hc15 (by norm_num)
  have hi15 : (-266126779/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-216588539/10000000000) := imul_px (-266126779/10000000000) (-216588539/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (625278461/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1067596903/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-588311869/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-313566463/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (39410962392264019609/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7885935473233042713/204800000000000000) := imul_nn (39410962392264019609/1024000000000000000) (7885935473233042713/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (826437/1048576) (845755/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1633/2048) (9659/1048576) (by norm_num) hx16
  have hc16r : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3525933807/5000000000) := cos_encl2 _ (1633/2048) (isub (6919751029/10000000000) (3525933807/5000000000) (imul_nn (6985661127/10000000000) (1746489379/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-32955049/5000000000) (32955049/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7219517227/10000000000) := sin_encl2 _ (1633/2048) (iadd (7090510801/10000000000) (7219517227/10000000000) (imul_nn (715486223/1000000000) (3577582899/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-64351429/10000000000) (64351429/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3525933807/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7219517227/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (810547843/5000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (844112019/5000000000) := imul_nn (810547843/5000000000) (844112019/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (415274929/2500000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (10802247/62500000) := imul_nn (415274929/2500000000) (10802247/62500000) hp16 hs16 (by norm_num)
  have hS16 : (11217393/39062500) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (955854461/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (242237989/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1414793057/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (20136355539536860351/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32233468215337751847/819200000000000000) := imul_nn (20136355539536860351/512000000000000000) (32233468215337751847/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1708867/1048576) (1728701/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3357/2048) (9917/1048576) (by norm_num) hx17
  have hc17r : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294360197/5000000000) := cos_encl2 _ (3357/2048) (isub (-97182609/1250000000) (-294360197/5000000000) (imul_py (-683105909/10000000000) (-683075357/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-94354963/10000000000) (94354963/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983101569/10000000000) := sin_encl2 _ (3357/2048) (iadd (1246216789/1250000000) (9983101569/10000000000) (imul_nn (9976194847/10000000000) (4988320517/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-1292107/2000000000) (1292107/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-294360197/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9983101569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-180396683/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-33403013/2500000000) := imul_px (-180396683/10000000000) (-33403013/2500000000) hp17 hc17 (by norm_num)
  have hi17 : (2262664377/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (115820517/500000000) := imul_nn (2262664377/10000000000) (115820517/500000000) hp17 hs17 (by norm_num)
  have hS17 : (107650237/400000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (115306431/312500000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (549428071/2000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3731203397/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (10271297338150415387/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1644187974479742581/40960000000000000) := imul_nn (10271297338150415387/256000000000000000) (1644187974479742581/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2540731/1048576) (2560837/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2491/1024) (10053/1048576) (by norm_num) hx18
  have hc18r : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3763762771/5000000000) := cos_encl2 _ (2491/1024) (isub (-1530542339/2000000000) (-3763762771/5000000000) (imul_py (-7590293037/10000000000) (-37949721/50000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-31209329/5000000000) (31209329/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6583334941/10000000000) := sin_encl2 _ (2491/1024) (iadd (6437495077/10000000000) (6583334941/10000000000) (imul_nn (3255132701/5000000000) (813820577/1250000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-2910813/400000000) (2910813/400000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3763762771/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6583334941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-215514147/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-829020387/5000000000) := imul_px (-215514147/1250000000) (-829020387/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (141794661/1000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (148318857/1000000000) := imul_nn (141794661/1000000000) (148318857/1000000000) hp18 hs18 (by norm_num)
  have hS18 : (967142749/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1015882509/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (833017393/2000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5214391967/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (83707455738695971071/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4187360283248347709/102400000000000000) := imul_nn (83707455738695971071/2048000000000000000) (4187360283248347709/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3327829/1048576) (3348651/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (815/256) (10411/1048576) (by norm_num) hx19
  have hc19r : (-624709361/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997303887/2000000000) := cos_encl2 _ (815/256) (isub (-624709361/625000000) (-1997303887/2000000000) (imul_py (-9991180837/10000000000) (-4995344187/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-4168939/10000000000) (4168939/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-519086957/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-320667317/10000000000) := sin_encl2 _ (815/256) (iadd (-519086957/10000000000) (-320667317/10000000000) (imul_py (-209943743/5000000000) (-104966697/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-99199471/10000000000) (99199471/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-624709361/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1997303887/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-519086957/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-320667317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-21899841/100000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2138288249/10000000000) := imul_px (-21899841/100000000) (-2138288249/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-113732107/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-68660473/10000000000) := imul_px (-113732107/10000000000) (-68660473/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1222841351/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-106523231/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (2025677429/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2572865747/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (85165672804839630021/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34082446076233949399/819200000000000000) := imul_nn (85165672804839630021/2048000000000000000) (34082446076233949399/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1018579/262144) (1023789/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (3989/1024) (2605/262144) (by norm_num) hx20
  have hc20r : (-3679082993/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7221764939/10000000000) := cos_encl2 _ (3989/1024) (isub (-3679082993/5000000000) (-7221764939/10000000000) (imul_py (-3645072719/5000000000) (-7289785487/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-17005137/2500000000) (17005137/2500000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-691742633/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6772199833/10000000000) := sin_encl2 _ (3989/1024) (iadd (-691742633/1000000000) (-6772199833/10000000000) (imul_py (-6844982067/10000000000) (-26736891/39062500) pt54.2 hd20.1 (by norm_num)) (imul_nx (-72444263/10000000000) (72444263/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3679082993/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7221764939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-691742633/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6772199833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-157009627/1000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-94083859/625000000) := imul_px (-157009627/1000000000) (-94083859/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-738025297/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-705816043/5000000000) := imul_px (-738025297/5000000000) (-705816043/5000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2792937621/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-64474599/400000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (321913033/1250000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (233381213/625000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (86552728382012412349/2048000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (216484573587434929/5120000000000000) := imul_nn (86552728382012412349/2048000000000000000) (216484573587434929/5120000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (149519/32768) (150193/32768) hx21r (by norm_num)
  have hd21 := dtrig _ (4683/1024) (337/32768) (by norm_num) hx21
  have hc21r : (-297766453/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1285058477/10000000000) := cos_encl2 _ (4683/1024) (isub (-297766453/2000000000) (-1285058477/10000000000) (imul_py (-1386982047/10000000000) (-277381739/2000000000) pt57.1 hd21.1 (by norm_num)) (imul_nx (-50925109/5000000000) (50925109/5000000000) pt57.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-4958805631/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9888558901/10000000000) := sin_encl2 _ (4683/1024) (iadd (-4958805631/5000000000) (-9888558901/10000000000) (imul_py (-198066939/200000000) (-9902823213/10000000000) pt57.2 hd21.1 (by norm_num)) (imul_nx (-1783039/1250000000) (1783039/1250000000) pt57.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-297766453/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1285058477/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-4958805631/5000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9888558901/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-309796653/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-261109919/10000000000) := imul_px (-309796653/10000000000) (-261109919/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-412731889/2000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-80369909/400000000) := imul_px (-412731889/2000000000) (-80369909/400000000) hp21 hs21 (by norm_num)
  have hS21 : (-1551367137/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-936487447/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (511644819/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1724851683/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (892589597/10000000000) (751443457/5000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (7102319609/10000000000) (1197731787/500000000) hT hI21 (by norm_num)
  have e3 := icmul (-6505729713/10000000000) (-5483308299/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (1489179493/10000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (3994842871/2000000000) := iadd (1489179493/10000000000) (3994842871/2000000000) (iadd (3997454603/5000000000) (12728761327/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-43090585737/10000000000) (-5199883131/2000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-417737517/5000000000) (-121915367/5000000000) hM hI21 (by norm_num)
  have f3 := icmul (-8667369669/2000000000) (-1687768089/400000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (-326276389/5000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (4543226931/2500000000) := isub (-326276389/5000000000) (4543226931/2500000000) (isub (-42846755003/10000000000) (-25163940621/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (24887039/2000000000) (75028877/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-1146399097/400000000) (-13945533099/5000000000) hT hi21 (by norm_num)
  have hY := iadd (-2853554223/1000000000) (-6935252111/2500000000) u1 u2 (by norm_num)
  have v1 := imul_px (-107560929/250000000) (-1812278781/5000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (478766059/5000000000) (249896261/2500000000) hM hi21 (by norm_num)
  have hYI := isub (-1325505551/2500000000) (-57276121/125000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-120705251433/625000000) (-964687701463/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (2168960571/5000000000) (6509971619/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (50377905517/10000000000) (5983053263/1000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-671718221/5000000000) (-435797909/5000000000) hwi hi21 (by norm_num)
  have hZ := iadd (1961378763/400000000) (14739734203/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-100838371/5000000000) (-113267423/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (3876593139/100000000) (39855125149/1000000000) hw hi21 (by norm_num)
  have hZI := isub (-49844116029/1250000000) (-387772581323/10000000000) g3 g4 (by norm_num)
  have hPR2 : (15554264941/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (6895189901/2000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (14034793/2500000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (9642569371/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15554264941/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (14034793/2500000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (33/64) (67/128) (56885/4096) (54547/262144) (15554264941/10000000000) (14034793/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile1 (σ t : ℝ) (h1 : (33/64) ≤ σ) (h2 : σ ≤ (67/128)) (h3 : (56885/4096) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56885/4096) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-31/64) ≤ σ - 1 ∧ σ - 1 ≤ (-61/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11672111/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11735495/16777216) := rpow_mid 2 (by norm_num) rp1 rp2 h1 h2
  have hx2r : (3942967736609951139/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (3942967736609951139/409600000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3505599/1048576) (3510849/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1713/512) (2625/1048576) (by norm_num) hx2
  have hc2r : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9787311787/10000000000) := cos_encl2 _ (1713/512) (isub (-9797491047/10000000000) (-9787311787/10000000000) (imul_py (-244810419/250000000) (-4896193037/5000000000) pt60.1 hd2.1 (by norm_num)) (imul_nx (-5074287/10000000000) (5074287/10000000000) pt60.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2002441127/10000000000) := sin_encl2 _ (1713/512) (iadd (-256434507/1250000000) (-2002441127/10000000000) (imul_py (-253370221/1250000000) (-405391083/2000000000) pt60.2 hd2.1 (by norm_num)) (imul_nx (-1532143/625000000) (1532143/625000000) pt60.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9787311787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2002441127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3426623559/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-136183011/200000000) := imul_px (-3426623559/5000000000) (-136183011/200000000) hp2 hc2 (by norm_num)
  have hi2 : (-1434987009/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1393122381/10000000000) := imul_px (-1434987009/10000000000) (-1393122381/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1573376441/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (63816989/200000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1434987009/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1393122381/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9440101/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4760739/8388608) := rpow_mid 3 (by norm_num) rp4 rp5 h1 h2
  have hx3r : (6249456004083242053/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (6249456004083242053/409600000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2821811/1048576) (2829645/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5519/2048) (3917/1048576) (by norm_num) hx3
  have hc3r : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9002277713/10000000000) := cos_encl2 _ (5519/2048) (isub (-2258654929/2500000000) (-9002277713/10000000000) (imul_py (-9018480177/10000000000) (-2254604313/2500000000) pt61.1 hd3.1 (by norm_num)) (imul_px (-16139539/10000000000) (16139539/10000000000) pt61.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4354223061/10000000000) := sin_encl2 _ (5519/2048) (iadd (857363017/2000000000) (4354223061/10000000000) (imul_nn (540063/1250000) (2160267073/5000000000) pt61.2 hd3.1 (by norm_num)) (imul_nx (-6737783/2000000000) (6737783/2000000000) pt61.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9002277713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4354223061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1281841589/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-506534641/1000000000) := imul_px (-1281841589/2500000000) (-506534641/1000000000) hp3 hc3 (by norm_num)
  have hi3 : (2412078819/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (77222733/312500000) := imul_nn (2412078819/10000000000) (77222733/312500000) hp3 hs3 (by norm_num)
  have hS3 : (-990306737/5000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-5857803/31250000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (97709181/1000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (43120203/400000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (8120429/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (2052215/4194304) := rpow_mid 4 (by norm_num) rp7 rp8 h1 h2
  have hx4r : (7885935473225192583/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (7885935473225192583/409600000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (211325/524288) (216195/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (835/2048) (2435/524288) (by norm_num) hx4
  have hc4r : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (367948349/400000000) := cos_encl2 _ (835/2048) (isub (1145222313/1250000000) (367948349/400000000) (imul_nn (2295048527/2500000000) (9180293121/10000000000) pt62.1 hd4.1 (by norm_num)) (imul_px (-4603901/2500000000) (4603901/2500000000) pt62.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (801552429/2000000000) := sin_encl2 _ (835/2048) (iadd (3922445583/10000000000) (801552429/2000000000) (imul_nn (3965082481/10000000000) (3965125247/10000000000) pt62.2 hd4.1 (by norm_num)) (imul_px (-21318449/5000000000) (21318449/5000000000) pt62.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (367948349/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (801552429/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2217220421/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4500801093/10000000000) := imul_nn (2217220421/5000000000) (4500801093/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (94926181/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (245117831/1250000000) := imul_nn (94926181/500000000) (245117831/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (306728421/1250000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2626304133/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (287561543/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3038947723/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3612623/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7316673/16777216) := rpow_mid 5 (by norm_num) rp10 rp11 h1 h2
  have hx5r : (18310575129752140959/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (18310575129752140959/819200000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3671919/1048576) (3683473/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7183/2048) (5777/1048576) (by norm_num) hx5
  have hc5r : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318778741/10000000000) := cos_encl2 _ (7183/2048) (isub (-9358327121/10000000000) (-9318778741/10000000000) (imul_py (-2334655949/2500000000) (-4669241033/5000000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-788133/400000000) (788133/400000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-11015067/31250000) := sin_encl2 _ (7183/2048) (iadd (-906943927/2500000000) (-11015067/31250000) (imul_py (-3576325713/10000000000) (-715254287/2000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-10289999/2000000000) (10289999/2000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318778741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-11015067/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4081238471/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1003302169/2500000000) := imul_px (-4081238471/10000000000) (-1003302169/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-1582100903/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1517993331/10000000000) := imul_px (-1582100903/10000000000) (-1517993331/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1627411103/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1386904543/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1293514527/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (190119299/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (820949/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3330089/8388608) := rpow_mid 6 (by norm_num) rp13 rp14 h1 h2
  have hx6r : (20384847481396955617/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (20384847481396955617/819200000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3163539/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6185/1024) (3181/524288) (by norm_num) hx6
  have hc6r : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860230201/5000000000) := cos_encl2 _ (6185/1024) (isub (9691066909/10000000000) (4860230201/5000000000) (imul_nn (2426418583/2500000000) (9705852979/10000000000) pt64.1 hd6.1 (by norm_num)) (imul_nx (-14607423/10000000000) (14607423/10000000000) pt64.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-469728543/2000000000) := sin_encl2 _ (6185/1024) (iadd (-308307901/1250000000) (-469728543/2000000000) (imul_py (-2407575119/10000000000) (-601882701/2500000000) pt64.2 hd6.1 (by norm_num)) (imul_px (-58888089/10000000000) (58888089/10000000000) pt64.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860230201/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469728543/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1896827623/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (241175281/625000000) := imul_nn (1896827623/5000000000) (241175281/625000000) hp6 hc6 (by norm_num)
  have hi6 : (-979130507/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-9193973/100000000) := imul_px (-979130507/10000000000) (-9193973/100000000) hp6 hs6 (by norm_num)
  have hS6 : (2166244143/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2471899953/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (15719201/500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (150389273/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (378655/1048576) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6151293/16777216) := rpow_mid 7 (by norm_num) rp16 rp17 h1 h2
  have hx7r : (22138619765791669883/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (22138619765791669883/819200000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1983841/1048576) (1997471/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (243/128) (6815/1048576) (by norm_num) hx7
  have hc7r : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1578251137/5000000000) := cos_encl2 _ (243/128) (isub (-3279641337/10000000000) (-1578251137/5000000000) (imul_py (-321810579/1000000000) (-3218037821/10000000000) pt65.1 hd7.1 (by norm_num)) (imul_px (-61535547/10000000000) (61535547/10000000000) pt65.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (296529879/312500000) := sin_encl2 _ (243/128) (iadd (2361731337/2500000000) (296529879/312500000) (imul_nn (9467840753/10000000000) (9468040723/10000000000) pt65.2 hd7.1 (by norm_num)) (imul_nx (-4183081/2000000000) (4183081/2000000000) pt65.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1578251137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (296529879/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-601233089/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-142481967/1250000000) := imul_px (-601233089/5000000000) (-142481967/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (852853183/2500000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1739542169/5000000000) := imul_nn (852853183/2500000000) (1739542169/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (192755593/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1332044217/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (232862297/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (408064143/1000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5649481/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5742015/16777216) := rpow_mid 8 (by norm_num) rp19 rp20 h1 h2
  have hx8r : (23657806419680856677/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (23657806419680856677/819200000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (245525/65536) (246443/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (7687/2048) (459/65536) (by norm_num) hx8
  have hc8r : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8145581999/10000000000) := cos_encl2 _ (7687/2048) (isub (-8226237013/10000000000) (-8145581999/10000000000) (imul_py (-4093004947/5000000000) (-4092904559/5000000000) pt66.1 hd8.1 (by norm_num)) (imul_nx (-40227119/10000000000) (40227119/10000000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5686152289/10000000000) := sin_encl2 _ (7687/2048) (iadd (-725119907/1250000000) (-5686152289/10000000000) (imul_py (-5743626209/10000000000) (-717935667/1250000000) pt66.2 hd8.1 (by norm_num)) (imul_nx (-57333047/10000000000) (57333047/10000000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8145581999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5686152289/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1407717953/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-342863133/1250000000) := imul_px (-1407717953/5000000000) (-342863133/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-99269137/500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1914728243/10000000000) := imul_px (-99269137/500000000) (-1914728243/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1851657941/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1410860847/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (435103503/2500000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2165913187/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2655849/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (2701835/8388608) := rpow_mid 9 (by norm_num) rp22 rp23 h1 h2
  have hx9r : (6249456004085881517/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (6249456004085881517/204800000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2821811/524288) (2829645/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5519/1024) (3917/524288) (by norm_num) hx9
  have hc9r : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6324818583/10000000000) := cos_encl2 _ (5519/1024) (isub (3104100203/5000000000) (6324818583/10000000000) (imul_nn (195825689/312500000) (6266596941/10000000000) pt67.1 hd9.1 (by norm_num)) (imul_nx (-29110821/5000000000) (29110821/5000000000) pt67.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3872947271/5000000000) := sin_encl2 _ (5519/1024) (iadd (-1567949717/2000000000) (-3872947271/5000000000) (imul_py (-7792930309/10000000000) (-3896356409/5000000000) pt67.2 hd9.1 (by norm_num)) (imul_px (-11704569/2500000000) (11704569/2500000000) pt67.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6324818583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3872947271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1965527873/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (2037121799/10000000000) := imul_nn (1965527873/10000000000) (2037121799/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-1262528129/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-490472943/2000000000) := imul_px (-1262528129/5000000000) (-490472943/2000000000) hp9 hs9 (by norm_num)
  have hS9 : (28467483/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (78282619/1250000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-392321123/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-35806441/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (5026691/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (5117939/16777216) := rpow_mid 10 (by norm_num) rp25 rp26 h1 h2
  have hx10r : (2619651060298261247/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (2619651060298261247/81920000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (294769/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1167/2048) (3983/524288) (by norm_num) hx10
  have hc10r : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4230471317/5000000000) := cos_encl2 _ (1167/2048) (isub (4189365389/5000000000) (4230471317/5000000000) (imul_nn (4209857609/5000000000) (4209979097/5000000000) pt68.1 hd10.1 (by norm_num)) (imul_px (-1024611/250000000) (1024611/250000000) pt68.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5458806667/10000000000) := sin_encl2 _ (1167/2048) (iadd (5330718653/10000000000) (5458806667/10000000000) (imul_nn (269734241/500000000) (10789681/20000000) pt68.2 hd10.1 (by norm_num)) (imul_px (-63966167/10000000000) (63966167/10000000000) pt68.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4230471317/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5458806667/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (78449567/312500000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2581035393/10000000000) := imul_nn (78449567/312500000) (2581035393/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1597158639/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (832612501/5000000000) := imul_nn (1597158639/10000000000) (832612501/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (656064019/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (641459269/2000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (812516393/10000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (689386737/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4782067/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (2436251/8388608) := rpow_mid 11 (by norm_num) rp28 rp29 h1 h2
  have hx11r : (13640427259308203309/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (13640427259308203309/409600000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1977503/1048576) (1994593/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3879/2048) (8545/1048576) (by norm_num) hx11
  have hc11r : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1549545409/5000000000) := cos_encl2 _ (3879/2048) (isub (-1626869103/5000000000) (-1549545409/5000000000) (imul_py (-3176467249/10000000000) (-127054471/400000000) pt69.1 hd11.1 (by norm_num)) (imul_px (-77270957/10000000000) (77270957/10000000000) pt69.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (475398841/500000000) := sin_encl2 _ (3879/2048) (iadd (4727945487/5000000000) (475398841/500000000) (imul_nn (9481776473/10000000000) (9482091321/10000000000) pt69.2 hd11.1 (by norm_num)) (imul_nx (-25885499/10000000000) (25885499/10000000000) pt69.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1549545409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (475398841/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-188992571/2000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-883344407/10000000000) := imul_px (-188992571/2000000000) (-883344407/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (2695244799/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (690335573/2500000000) := imul_nn (2695244799/10000000000) (690335573/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1679293221/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1161975969/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (438470149/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2070057883/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4569153/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4658727/16777216) := rpow_mid 12 (by norm_num) rp31 rp32 h1 h2
  have hx12r : (28270782954627415751/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (28270782954627415751/819200000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3244611/1048576) (3261885/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3177/1024) (8637/1048576) (by norm_num) hx12
  have hc12r : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988820099/10000000000) := cos_encl2 _ (3177/1024) (isub (-9995591037/10000000000) (-9988820099/10000000000) (imul_py (-1998475011/2000000000) (-9992036081/10000000000) pt70.1 hd12.1 (by norm_num)) (imul_px (-1607991/5000000000) (1607991/5000000000) pt70.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472742691/10000000000) := sin_encl2 _ (3177/1024) (iadd (61623471/2000000000) (472742691/10000000000) (imul_nn (1952117/50000000) (195218323/5000000000) pt70.2 hd12.1 (by norm_num)) (imul_nx (-16461209/2000000000) (16461209/2000000000) pt70.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9988820099/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (472742691/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2775593391/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-54407653/200000000) := imul_px (-2775593391/10000000000) (-54407653/200000000) hp12 hc12 (by norm_num)
  have hi12 : (3356541/400000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (131272027/10000000000) := imul_nn (3356541/400000000) (131272027/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-109630017/1000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-49553839/1250000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3591674717/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4271387793/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4381673/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2235183/8388608) := rpow_mid 13 (by norm_num) rp34 rp35 h1 h2
  have hx13r : (29181428839829234823/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (29181428839829234823/819200000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4410165/1048576) (4427979/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8631/2048) (8907/1048576) (by norm_num) hx13
  have hc13r : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-940438223/2000000000) := cos_encl2 _ (8631/2048) (isub (-4851613681/10000000000) (-940438223/2000000000) (imul_py (-4776988569/10000000000) (-4776816227/10000000000) pt71.1 hd13.1 (by norm_num)) (imul_nx (-9328139/1250000000) (9328139/1250000000) pt71.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8744342001/10000000000) := sin_encl2 _ (8631/2048) (iadd (-1765162807/2000000000) (-8744342001/10000000000) (imul_py (-2196309123/2500000000) (-1098114943/1250000000) pt71.2 hd13.1 (by norm_num)) (imul_nx (-40577543/10000000000) (40577543/10000000000) pt71.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-940438223/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8744342001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-646367337/5000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1228062143/10000000000) := imul_px (-646367337/5000000000) (-1228062143/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-47033571/200000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2283742859/10000000000) := imul_px (-47033571/200000000) (-2283742859/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-597258711/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-324898571/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1239996167/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (993822467/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (2107479/8388608) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (268923/1048576) := rpow_mid 14 (by norm_num) rp37 rp38 h1 h2
  have hx14r : (375306940487776483/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (375306940487776483/10240000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5489043/1048576) (5507693/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10739/2048) (9325/1048576) (by norm_num) hx14
  have hc14r : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5142902451/10000000000) := cos_encl2 _ (10739/2048) (isub (2494678371/5000000000) (5142902451/10000000000) (imul_nn (5066029429/10000000000) (1266557441/2500000000) pt72.1 hd14.1 (by norm_num)) (imul_nx (-76672687/10000000000) (76672687/10000000000) pt72.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2144070531/2500000000) := sin_encl2 _ (10739/2048) (iadd (-8666731147/10000000000) (-2144070531/2500000000) (imul_py (-8621677099/10000000000) (-2155334043/2500000000) pt72.2 hd14.1 (by norm_num)) (imul_px (-1407939/312500000) (1407939/312500000) pt72.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5142902451/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2144070531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (626740727/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1318974263/10000000000) := imul_nn (626740727/5000000000) (1318974263/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1111356421/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2154628571/10000000000) := imul_px (-1111356421/5000000000) (-2154628571/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-113555339/1000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-298358/9765625) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-39308667/400000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-166983637/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (4065457/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2076195/8388608) := rpow_mid 15 (by norm_num) rp40 rp41 h1 h2
  have hx15r : (30809487137929160167/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (30809487137929160167/819200000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3246983/524288) (3256441/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6351/1024) (4729/524288) (by norm_num) hx15
  have hc15r : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987242251/5000000000) := cos_encl2 _ (6351/1024) (isub (9959476231/10000000000) (4987242251/5000000000) (imul_nn (9966777639/10000000000) (4983591547/5000000000) pt73.1 hd15.1 (by norm_num)) (imul_nx (-228169/312500000) (228169/312500000) pt73.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-719546599/10000000000) := sin_encl2 _ (6351/1024) (iadd (-899384557/10000000000) (-719546599/10000000000) (imul_py (-809482043/10000000000) (-809449113/10000000000) pt73.2 hd15.1 (by norm_num)) (imul_px (-44951257/5000000000) (44951257/5000000000) pt73.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4987242251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-719546599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (1206690739/5000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (123435109/500000000) := imul_nn (1206690739/5000000000) (123435109/500000000) hp15 hc15 (by norm_num)
  have hi15 : (-44519847/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-87180309/5000000000) := imul_px (-44519847/2000000000) (-87180309/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (159728511/1250000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (540795897/2500000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-120531591/1000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-68268851/2000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (982603/4194304) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (2008241/8388608) := rpow_mid 16 (by norm_num) rp43 rp44 h1 h2
  have hx16r : (15771870946455652717/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2465524521252521133/64000000000000000) := imul_nn (15771870946455652717/409600000000000000) (2465524521252521133/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (845301/1048576) (864779/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (835/1024) (9739/1048576) (by norm_num) hx16
  have hc16r : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6923173669/10000000000) := cos_encl2 _ (835/1024) (isub (1696910837/2500000000) (6923173669/10000000000) (imul_nn (6855260661/10000000000) (1713889089/2500000000) pt74.1 hd16.1 (by norm_num)) (imul_px (-67617313/10000000000) (67617313/10000000000) pt74.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835968919/2500000000) := sin_encl2 _ (835/1024) (iadd (7216215123/10000000000) (1835968919/2500000000) (imul_nn (3639944197/5000000000) (1456040481/2000000000) pt74.2 hd16.1 (by norm_num)) (imul_px (-63673271/10000000000) (63673271/10000000000) pt74.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6923173669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1835968919/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (198768339/1250000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1657414581/10000000000) := imul_nn (198768339/1250000000) (1657414581/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (1690548569/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (351626211/2000000000) := imul_nn (1690548569/10000000000) (351626211/2000000000) hp16 hs16 (by norm_num)
  have hS16 : (7169937/25000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3820598169/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (485232659/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (3541967/25000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3807645/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1946435/8388608) := rpow_mid 17 (by norm_num) rp46 rp47 h1 h2
  have hx17r : (8058367053829218763/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (10077739864811143827/256000000000000000) := imul_nn (8058367053829218763/204800000000000000) (10077739864811143827/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1728433/1048576) (1748047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3395/2048) (9807/1048576) (by norm_num) hx17
  have hc17r : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774879417/10000000000) := cos_encl2 _ (3395/2048) (isub (-240316233/2500000000) (-774879417/10000000000) (imul_py (-868091159/10000000000) (-86805319/1000000000) pt75.1 hd17.1 (by norm_num)) (imul_px (-93173773/10000000000) (93173773/10000000000) pt75.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246296077/1250000000) := sin_encl2 _ (3395/2048) (iadd (1244211867/1250000000) (1246296077/1250000000) (imul_nn (9961813919/10000000000) (9962249633/10000000000) pt75.2 hd17.1 (by norm_num)) (imul_nx (-8118983/10000000000) (8118983/10000000000) pt75.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-774879417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1246296077/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-44609063/2000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-87930731/5000000000) := imul_px (-44609063/2000000000) (-87930731/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (564756047/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2313455873/10000000000) := imul_nn (564756047/2500000000) (2313455873/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (528985897/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3644736707/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2744256847/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3730242673/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (923853/4194304) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3779813/16777216) := rpow_mid 18 (by norm_num) rp49 rp50 h1 h2
  have hx18r : (4110469936196745431/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (514052617141992121/12800000000000000) := imul_nn (4110469936196745431/102400000000000000) (514052617141992121/12800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2560689/1048576) (2580815/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5021/2048) (10063/1048576) (by norm_num) hx18
  have hc18r : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-306058091/400000000) := cos_encl2 _ (5021/2048) (isub (-7773972173/10000000000) (-306058091/400000000) (imul_py (-1928222453/2500000000) (-1928133659/2500000000) pt76.1 hd18.1 (by norm_num)) (imul_px (-61082361/10000000000) (61082361/10000000000) pt76.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6438870449/10000000000) := sin_encl2 _ (5021/2048) (iadd (1258107769/2000000000) (6438870449/10000000000) (imul_nn (6364558097/10000000000) (6364851197/10000000000) pt76.2 hd18.1 (by norm_num)) (imul_nx (-18504813/2500000000) (18504813/2500000000) pt76.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-306058091/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6438870449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-437858121/2500000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-842668669/5000000000) := imul_px (-437858121/2500000000) (-842668669/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (346394371/2500000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1450641527/10000000000) := imul_nn (346394371/2500000000) (1450641527/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (893497001/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (1959399369/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (4129834331/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (25904421/50000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3592295/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3675893/16777216) := rpow_mid 19 (by norm_num) rp52 rp53 h1 h2
  have hx19r : (33498882265965882123/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1309171181112276769/32000000000000000) := imul_nn (33498882265965882123/819200000000000000) (1309171181112276769/32000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1673935/524288) (1684273/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6559/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4987437071/5000000000) := cos_encl2 _ (6559/2048) (isub (-4993694273/5000000000) (-4987437071/5000000000) (imul_py (-1247671737/1250000000) (-1247611099/1250000000) pt77.1 hd19.1 (by norm_num)) (imul_nx (-120293/200000000) (120293/200000000) pt77.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102324947/2000000000) := sin_encl2 _ (6559/2048) (iadd (-44279301/625000000) (-102324947/2000000000) (imul_py (-610061601/10000000000) (-12200639/200000000) pt77.2 hd19.1 (by norm_num)) (imul_nx (-19681443/2000000000) (19681443/2000000000) pt77.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4987437071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-102324947/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-136764987/625000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-533948697/2500000000) := imul_px (-136764987/625000000) (-533948697/2500000000) hp19 hc19 (by norm_num)
  have hi19 : (-1212701/78125000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-6846737/625000000) := imul_px (-1212701/78125000) (-6846737/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-1294742791/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-176395419/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3974608603/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (633917051/1250000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3497129/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3579947/16777216) := rpow_mid 20 (by norm_num) rp55 rp56 h1 h2
  have hx20r : (34082446076213038473/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (10655819697034733059/256000000000000000) := imul_nn (34082446076213038473/819200000000000000) (10655819697034733059/256000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2047571/524288) (2058157/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8019/2048) (5293/524288) (by norm_num) hx20
  have hc20r : (-1444444813/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7080732341/10000000000) := cos_encl2 _ (8019/2048) (isub (-1444444813/2000000000) (-7080732341/10000000000) (imul_py (-715166043/1000000000) (-893911997/1250000000) pt78.1 hd20.1 (by norm_num)) (imul_nx (-14112727/2000000000) (14112727/2000000000) pt78.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-882718283/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3458494759/5000000000) := sin_encl2 _ (8019/2048) (iadd (-882718283/1250000000) (-3458494759/5000000000) (imul_py (-6989545987/10000000000) (-1397837959/2000000000) pt78.2 hd20.1 (by norm_num)) (imul_nx (-72200277/10000000000) (72200277/10000000000) pt78.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1444444813/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7080732341/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-882718283/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3458494759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1541088783/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-295188837/2000000000) := imul_px (-1541088783/10000000000) (-295188837/2000000000) hp20 hc20 (by norm_num)
  have hi20 : (-753422897/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1441812791/10000000000) := imul_px (-753422897/5000000000) (-1441812791/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-1417915787/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-413084901/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2467762809/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (3629523617/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (852237/4194304) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (54547/262144) := rpow_mid 21 (by norm_num) rp58 rp59 h1 h2
  have hx21r : (34637531773968666337/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (67683539443658789/1600000000000000) := imul_nn (34637531773968666337/819200000000000000) (67683539443658789/1600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1201413/262144) (1206779/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9407/2048) (2683/262144) (by norm_num) hx21
  have hc21r : (-258015991/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086771791/10000000000) := cos_encl2 _ (9407/2048) (isub (-258015991/2000000000) (-1086771791/10000000000) (imul_py (-1188456997/10000000000) (-1188394749/10000000000) pt79.1 hd21.1 (by norm_num)) (imul_nx (-50811479/5000000000) (50811479/5000000000) pt79.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9941291011/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1983288729/2000000000) := sin_encl2 _ (9407/2048) (iadd (-9941291011/10000000000) (-1983288729/2000000000) (imul_py (-1241140919/1250000000) (-1241075913/1250000000) pt79.2 hd21.1 (by norm_num)) (imul_nx (-12163659/10000000000) (12163659/10000000000) pt79.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-258015991/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1086771791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9941291011/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1983288729/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-134220107/5000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-220820219/10000000000) := imul_px (-134220107/5000000000) (-220820219/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1034293367/5000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1007456801/5000000000) := imul_px (-1034293367/5000000000) (-1007456801/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-776067947/2500000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1873159823/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (15967043/400000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (322922003/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (27896179/312500000) (46988489/312500000) hM hS21 (by norm_num)
  have e2 := imul_nn (138593329/250000000) (2243424931/1000000000) hT hI21 (by norm_num)
  have e3 := icmul (-2818622247/5000000000) (-4637224599/10000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (399583197/5000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (19300656359/10000000000) := iadd (399583197/5000000000) (19300656359/10000000000) (iadd (804551361/1250000000) (11968940479/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-43132401367/10000000000) (-26014330207/10000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-782076727/10000000000) (-47558087/2500000000) hM hI21 (by norm_num)
  have f3 := icmul (-21720160707/5000000000) (-21156592821/5000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (-628983377/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (9104033967/5000000000) := isub (-628983377/10000000000) (9104033967/5000000000) (isub (-42942169019/10000000000) (-630806337/250000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (33/64) ≤ σ ∧ σ ≤ (67/128) := ⟨h1, h2⟩
  have h2s : (1/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (21046927/2000000000) (130025729/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-28742043019/10000000000) (-27982998107/10000000000) hT hi21 (by norm_num)
  have hY := iadd (-447450131/156250000) (-13926486189/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-3729850943/10000000000) (-3066737831/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (960232263/10000000000) (10019717/100000000) hM hi21 (by norm_num)
  have hYI := isub (-4731822643/10000000000) (-2013485047/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2535400391/10000000000) (-245727539/1000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-483278846741/2500000000) (-965602948963/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4339981079/10000000000) (1628265381/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (42644930931/10000000000) (51892590817/10000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-1347283267/10000000000) (-87446869/1000000000) hwi hi21 (by norm_num)
  have hZ := iadd (2581102979/625000000) (51018122127/10000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-174836763/10000000000) (-95835557/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (389121303199/10000000000) (399881684477/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-10001413031/250000000) (-97304284689/2500000000) g3 g4 (by norm_num)
  have hPR2 : (14889532137/10000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (33821513417/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-12689013/625000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (19029466801/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (14889532137/10000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 21 σ t (33/64) (67/128) (3557/256) (54547/262144) (14889532137/10000000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile2 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (28429/2048) ≤ t) (h4 : t ≤ (56885/4096)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28429/2048) ≤ t ∧ t ≤ (56885/4096) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp80 rp81 h1 h2
  have hx2r : (9852740598056104503/1024000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (3942967736620304209/409600000000000000) := imul_nn (9852740598056104503/1024000000000000000) (3942967736620304209/409600000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1750303/524288) (1752801/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (3421/1024) (1249/524288) (by norm_num) hx2
  have hc2r : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4898727311/5000000000) := cos_encl2 _ (3421/1024) (isub (-2451728021/2500000000) (-4898727311/5000000000) (imul_py (-9802197261/10000000000) (-1960433889/2000000000) pt0.1 hd2.1 (by norm_num)) (imul_nx (-4714823/10000000000) (4714823/10000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-977883039/5000000000) := sin_encl2 _ (3421/1024) (iadd (-250309353/1250000000) (-977883039/5000000000) (imul_py (-98956163/500000000) (-989558821/5000000000) pt0.2 hd2.1 (by norm_num)) (imul_nx (-5837891/2500000000) (5837891/2500000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2451728021/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4898727311/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-250309353/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-977883039/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6822789637/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-677939567/1000000000) := imul_px (-6822789637/10000000000) (-677939567/1000000000) hp2 hc2 (by norm_num)
  have hi2 : (-696573211/5000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-338325427/2500000000) := imul_px (-696573211/5000000000) (-338325427/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (3177210363/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (322060433/1000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-696573211/5000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-338325427/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp82 rp83 h1 h2
  have hx3r : (15616224377259601681/1024000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (12498912008187201623/819200000000000000) := imul_nn (15616224377259601681/1024000000000000000) (12498912008187201623/819200000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2814217/1048576) (2821879/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (43/16) (3831/1048576) (by norm_num) hx3
  have hc3r : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8970507963/10000000000) := cos_encl2 _ (43/16) (isub (-4501310059/5000000000) (-8970507963/10000000000) (imul_py (-898659403/1000000000) (-8986534051/10000000000) pt3.1 hd3.1 (by norm_num)) (imul_px (-2003261/1250000000) (2003261/1250000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4419303749/10000000000) := sin_encl2 _ (43/16) (iadd (1088402239/2500000000) (4419303749/10000000000) (imul_nn (2193220857/5000000000) (4386470991/10000000000) pt3.2 hd3.1 (by norm_num)) (imul_nx (-16416379/5000000000) (16416379/5000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-4501310059/5000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-8970507963/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (1088402239/2500000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4419303749/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1266385439/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1000866741/2000000000) := imul_px (-1266385439/2500000000) (-1000866741/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (1214363341/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1243314023/5000000000) := imul_nn (1214363341/5000000000) (1243314023/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1888331393/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-2853967/16000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (51779013/500000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (566663169/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp84 rp85 h1 h2
  have hx4r : (19705481196125428491/1024000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (788593547323555703/40960000000000000) := imul_nn (19705481196125428491/1024000000000000000) (788593547323555703/40960000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (412777/1048576) (422807/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (51/128) (5015/1048576) (by norm_num) hx4
  have hc4r : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (2308809781/2500000000) := cos_encl2 _ (51/128) (isub (367920887/400000000) (2308809781/2500000000) (imul_nn (9216577943/10000000000) (2304170839/2500000000) pt6.1 hd4.1 (by norm_num)) (imul_px (-2319471/1250000000) (2319471/1250000000) pt6.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (784773503/2000000000) := sin_encl2 _ (51/128) (iadd (1917831153/5000000000) (784773503/2000000000) (imul_nn (3879742723/10000000000) (1939893549/5000000000) pt6.2 hd4.1 (by norm_num)) (imul_px (-44080417/10000000000) (44080417/10000000000) pt6.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (367920887/400000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (2308809781/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (1917831153/5000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (784773503/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (550503339/1250000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2234999829/5000000000) := imul_nn (550503339/1250000000) (2234999829/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (918260411/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1899213027/10000000000) := imul_nn (918260411/5000000000) (1899213027/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2515695319/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2686270283/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1436050541/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (606507873/2000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp86 rp87 h1 h2
  have hx5r : (45754710412562504643/2048000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (1831057512977288123/81920000000000000) := imul_nn (45754710412562504643/2048000000000000000) (1831057512977288123/81920000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3661217/1048576) (3672671/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3581/1024) (5727/1048576) (by norm_num) hx5
  have hc5r : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4677827459/5000000000) := cos_encl2 _ (3581/1024) (isub (-9393812301/10000000000) (-4677827459/5000000000) (imul_py (-9374803523/10000000000) (-585916481/625000000) pt9.1 hd5.1 (by norm_num)) (imul_nx (-9504389/5000000000) (9504389/5000000000) pt9.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3429127799/10000000000) := sin_encl2 _ (3581/1024) (iadd (-706316861/2000000000) (-3429127799/10000000000) (imul_py (-435047751/1250000000) (-217520631/625000000) pt9.2 hd5.1 (by norm_num)) (imul_nx (-51202297/10000000000) (51202297/10000000000) pt9.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9393812301/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-4677827459/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-706316861/2000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-3429127799/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-252845331/625000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1989372961/5000000000) := imul_px (-252845331/625000000) (-1989372961/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-380226717/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1458329573/10000000000) := imul_px (-380226717/2500000000) (-1458329573/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1529829977/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1292475639/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (675597107/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (6149257/39062500) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (50937929950657822909/2048000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (4076969496283541453/163840000000000000) := imul_nn (50937929950657822909/2048000000000000000) (4076969496283541453/163840000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (6314887/1048576) (6327417/1048576) hx6r (by norm_num)
  have hd6 := dtrig _ (6173/1024) (6265/1048576) (by norm_num) hx6
  have hc6r : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9692036691/10000000000) := cos_encl2 _ (6173/1024) (isub (2415434353/2500000000) (9692036691/10000000000) (imul_nn (9676800689/10000000000) (4838486707/5000000000) pt12.1 hd6.1 (by norm_num)) (imul_nx (-15063277/10000000000) (15063277/10000000000) pt12.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2463284979/10000000000) := sin_encl2 _ (6173/1024) (iadd (-1289482677/5000000000) (-2463284979/10000000000) (imul_py (-2521147667/10000000000) (-1260551333/5000000000) pt12.2 hd6.1 (by norm_num)) (imul_px (-57817687/10000000000) (57817687/10000000000) pt12.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (2415434353/2500000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (9692036691/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-1289482677/5000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-2463284979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1864799867/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1897018883/5000000000) := imul_nn (1864799867/5000000000) (1897018883/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1009559937/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-118858889/1250000000) := imul_px (-1009559937/10000000000) (-118858889/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (2199769757/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2501562127/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (341634277/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (15583467/250000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp90 rp91 h1 h2
  have hx7r : (55320279627466940591/2048000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (5534654941453108227/204800000000000000) := imul_nn (55320279627466940591/2048000000000000000) (5534654941453108227/204800000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (985195/524288) (992149/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1931/1024) (3477/524288) (by norm_num) hx7
  have hc7r : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3034525319/10000000000) := cos_encl2 _ (1931/1024) (isub (-790176617/2500000000) (-3034525319/10000000000) (imul_py (-1548824977/5000000000) (-3097581833/10000000000) pt15.1 hd7.1 (by norm_num)) (imul_px (-31528257/5000000000) (31528257/5000000000) pt15.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (4764337331/5000000000) := sin_encl2 _ (1931/1024) (iadd (4743689631/5000000000) (4764337331/5000000000) (imul_nn (594245151/625000000) (2377032877/2500000000) pt15.2 hd7.1 (by norm_num)) (imul_nx (-10271577/5000000000) (10271577/5000000000) pt15.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-790176617/2500000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-3034525319/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4743689631/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (4764337331/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-114137487/1000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-134909407/1250000000) := imul_px (-114137487/1000000000) (-134909407/1250000000) hp7 hc7 (by norm_num)
  have hi7 : (3374331273/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1720468179/5000000000) := imul_nn (3374331273/10000000000) (1720468179/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (1058394887/10000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1422286871/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (74319311/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2032137519/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp92 rp93 h1 h2
  have hx8r : (59116443588389476529/2048000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (23657806419701631079/819200000000000000) := imul_nn (59116443588389476529/2048000000000000000) (23657806419701631079/819200000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1957013/524288) (1964395/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (7659/2048) (3691/524288) (by norm_num) hx8
  have hc8r : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8223920143/10000000000) := cos_encl2 _ (7659/2048) (isub (-8303412139/10000000000) (-8223920143/10000000000) (imul_py (-4131884267/5000000000) (-2065890937/2500000000) pt18.1 hd8.1 (by norm_num)) (imul_nx (-7928721/2000000000) (7928721/2000000000) pt18.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2786429063/5000000000) := sin_encl2 _ (7659/2048) (iadd (-5689351929/10000000000) (-2786429063/5000000000) (imul_py (-5631174801/10000000000) (-2815517627/5000000000) pt18.2 hd8.1 (by norm_num)) (imul_nx (-7272141/1250000000) (7272141/1250000000) pt18.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8303412139/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8223920143/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-5689351929/10000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-2786429063/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2796054521/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2724658927/10000000000) := imul_px (-2796054521/10000000000) (-2724658927/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1915807371/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1846338167/10000000000) := imul_px (-1915807371/10000000000) (-1846338167/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-868829817/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-162796507/1250000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1800158179/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2217936871/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp94 rp95 h1 h2
  have hx9r : (15616224377266197209/512000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (24997824016364311847/819200000000000000) := imul_nn (15616224377266197209/512000000000000000) (24997824016364311847/819200000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (5628435/1048576) (5643757/1048576) hx9r (by norm_num)
  have hd9 := dtrig _ (43/8) (7661/1048576) (by norm_num) hx9
  have hc9r : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1552343727/2500000000) := cos_encl2 _ (43/8) (isub (3047004901/5000000000) (1552343727/2500000000) (imul_nn (307580513/500000000) (123035489/200000000) pt21.1 hd9.1 (by norm_num)) (imul_nx (-28800229/5000000000) (28800229/5000000000) pt21.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-244960341/312500000) := sin_encl2 _ (43/8) (iadd (-7928832277/10000000000) (-244960341/312500000) (imul_py (-1970971701/2500000000) (-1576735277/2000000000) pt21.2 hd9.1 (by norm_num)) (imul_px (-44945473/10000000000) (44945473/10000000000) pt21.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3047004901/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1552343727/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-7928832277/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-244960341/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (948269039/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (982950787/5000000000) := imul_nn (948269039/5000000000) (982950787/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2510285509/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-243951883/1000000000) := imul_px (-2510285509/10000000000) (-243951883/1000000000) hp9 hs9 (by norm_num)
  have hS9 : (39719611/2500000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (331764759/5000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-71012733/1000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-221581959/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp96 rp97 h1 h2
  have hx10r : (6546019160870112419/204800000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (13098255301501704813/409600000000000000) := imul_nn (6546019160870112419/204800000000000000) (13098255301501704813/409600000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (573627/1048576) (589637/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (71/128) (8005/1048576) (by norm_num) hx10
  have hc10r : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8540858119/10000000000) := cos_encl2 _ (71/128) (isub (8460195541/10000000000) (8540858119/10000000000) (imul_nn (4250201487/5000000000) (4250325343/5000000000) pt24.1 hd10.1 (by norm_num)) (imul_px (-40207433/10000000000) (40207433/10000000000) pt24.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5331672159/10000000000) := sin_encl2 _ (71/128) (iadd (650215997/1250000000) (5331672159/10000000000) (imul_nn (5266623329/10000000000) (2633388403/5000000000) pt24.2 hd10.1 (by norm_num)) (imul_px (-64895353/10000000000) (64895353/10000000000) pt24.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (8460195541/10000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8540858119/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (650215997/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5331672159/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2489603247/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2558964333/10000000000) := imul_nn (2489603247/10000000000) (2558964333/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (765362857/5000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1597445913/10000000000) := imul_nn (765362857/5000000000) (1597445913/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (2648481691/10000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3222493851/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (51287399/625000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (687931977/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp98 rp99 h1 h2
  have hx11r : (34084882355179125593/1024000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (27280854518637215151/819200000000000000) := imul_nn (34084882355179125593/1024000000000000000) (27280854518637215151/819200000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1960789/1048576) (1977515/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (1923/1024) (8363/1048576) (by norm_num) hx11
  have hc11r : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-14735771/50000000) := cos_encl2 _ (1923/1024) (isub (-774824361/2500000000) (-14735771/50000000) (imul_py (-30232739/100000000) (-188948609/625000000) pt27.1 hd11.1 (by norm_num)) (imul_px (-9502943/1250000000) (9502943/1250000000) pt27.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9556153847/10000000000) := sin_encl2 _ (1923/1024) (iadd (2376906491/2500000000) (9556153847/10000000000) (imul_nn (4765869161/5000000000) (9532041489/10000000000) pt27.2 hd11.1 (by norm_num)) (imul_nx (-12056179/5000000000) (12056179/5000000000) pt27.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-774824361/2500000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-14735771/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (2376906491/2500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9556153847/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-883404227/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-824447033/10000000000) := imul_px (-883404227/10000000000) (-824447033/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (1329847963/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2723825917/10000000000) := imul_nn (1329847963/5000000000) (2723825917/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (220634683/1250000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1199023409/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (348029431/1000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (4099689871/10000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp100 rp101 h1 h2
  have hx12r : (70643411146796414027/2048000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (28270782954648235661/819200000000000000) := imul_nn (70643411146796414027/2048000000000000000) (28270782954648235661/819200000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3227057/1048576) (3244623/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (395/128) (8783/1048576) (by norm_num) hx12
  have hc12r : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2494876731/2500000000) := cos_encl2 _ (395/128) (isub (-1997835171/2000000000) (-2494876731/2500000000) (imul_py (-9984516517/10000000000) (-4992083131/5000000000) pt30.1 hd12.1 (by norm_num)) (imul_px (-2329669/5000000000) (2329669/5000000000) pt30.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (319947893/5000000000) := sin_encl2 _ (395/128) (iadd (472613223/10000000000) (319947893/5000000000) (imul_nn (556244747/10000000000) (278132131/5000000000) pt30.2 hd12.1 (by norm_num)) (imul_nx (-20907881/2500000000) (20907881/2500000000) pt30.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-1997835171/2000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2494876731/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (472613223/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (319947893/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-544096503/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-533118537/2000000000) := imul_px (-544096503/2000000000) (-533118537/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (25247627/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (43567791/2500000000) := imul_nn (25247627/2000000000) (43567791/2500000000) hp12 hs12 (by norm_num)
  have hS12 : (-955405051/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-267545867/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (721306489/2000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (854792207/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp102 rp103 h1 h2
  have hx13r : (72918945283247368971/2048000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (2918142883985006611/81920000000000000) := imul_nn (72918945283247368971/2048000000000000000) (2918142883985006611/81920000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (2196027/524288) (2205125/524288) hx13r (by norm_num)
  have hd13 := dtrig _ (2149/512) (4549/524288) (by norm_num) hx13
  have hc13r : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4850730641/10000000000) := cos_encl2 _ (2149/512) (isub (-2500963967/5000000000) (-4850730641/10000000000) (imul_py (-2463211003/5000000000) (-4926236569/10000000000) pt33.1 hd13.1 (by norm_num)) (imul_nx (-9438241/1250000000) (9438241/1250000000) pt33.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8659247779/10000000000) := sin_encl2 _ (2149/512) (iadd (-8745063833/10000000000) (-8659247779/10000000000) (imul_py (-8702319589/10000000000) (-8701992023/10000000000) pt33.2 hd13.1 (by norm_num)) (imul_nx (-10686061/2500000000) (10686061/2500000000) pt33.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2500963967/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-4850730641/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8745063833/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8659247779/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1306345319/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1241722483/10000000000) := imul_px (-1306345319/10000000000) (-1241722483/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-1141966993/5000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2216652181/10000000000) := imul_px (-1141966993/5000000000) (-2216652181/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-226175037/1000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-30185367/200000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1322598459/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (1028654427/5000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp104 rp105 h1 h2
  have hx14r : (937822010295068791/25600000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (3753069404880370163/102400000000000000) := imul_nn (937822010295068791/25600000000000000) (3753069404880370163/102400000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5471199/1048576) (5489697/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (669/128) (9249/1048576) (by norm_num) hx14
  have hc14r : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2497477177/5000000000) := cos_encl2 _ (669/128) (isub (2420581173/5000000000) (2497477177/5000000000) (imul_nn (4917962689/10000000000) (4918154011/10000000000) pt36.1 hd14.1 (by norm_num)) (imul_nx (-76800343/10000000000) (76800343/10000000000) pt36.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8663275499/10000000000) := sin_encl2 _ (669/128) (iadd (-8750375699/10000000000) (-8663275499/10000000000) (imul_py (-1741398991/2000000000) (-8706656243/10000000000) pt36.2 hd14.1 (by norm_num)) (imul_px (-5422593/1250000000) (5422593/1250000000) pt36.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2420581173/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (2497477177/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8750375699/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-8663275499/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (119143087/1000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (627444619/5000000000) := imul_nn (119143087/1000000000) (627444619/5000000000) hp14 hc14 (by norm_num)
  have hi14 : (-17174757/78125000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-266508669/1250000000) := imul_px (-17174757/78125000) (-266508669/1250000000) hp14 hs14 (by norm_num)
  have hS14 : (-2140639/20000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-31797389/1250000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-875770437/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-37380249/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp106 rp107 h1 h2
  have hx15r : (76987159167108033259/2048000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (120349559132617243/3200000000000000) := imul_nn (76987159167108033259/2048000000000000000) (120349559132617243/3200000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6475435/1048576) (6494549/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6333/1024) (9557/1048576) (by norm_num) hx15
  have hc15r : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (249009707/250000000) := cos_encl2 _ (6333/1024) (isub (9942028003/10000000000) (249009707/250000000) (imul_nn (398040059/400000000) (1243926851/1250000000) pt39.1 hd15.1 (by norm_num)) (imul_nx (-280421/312500000) (280421/312500000) pt39.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-893811621/10000000000) := sin_encl2 _ (6333/1024) (iadd (-107525219/1000000000) (-893811621/10000000000) (imul_py (-984552353/10000000000) (-492255729/5000000000) pt39.2 hd15.1 (by norm_num)) (imul_px (-90699837/10000000000) (90699837/10000000000) pt39.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9942028003/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (249009707/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-107525219/1000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-893811621/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2358719183/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (150850341/625000000) := imul_nn (2358719183/10000000000) (150850341/625000000) hp15 hc15 (by norm_num)
  have hi15 : (-260555561/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-212054383/10000000000) := imul_px (-260555561/10000000000) (-212054383/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1288399683/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (269903293/1250000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-568162999/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-286814881/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp108 rp109 h1 h2
  have hx16r : (39410962392264019609/1024000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (7885935473233042713/204800000000000000) := imul_nn (39410962392264019609/1024000000000000000) (7885935473233042713/204800000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (826437/1048576) (845755/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (1633/2048) (9659/1048576) (by norm_num) hx16
  have hc16r : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (3525933807/5000000000) := cos_encl2 _ (1633/2048) (isub (6919751029/10000000000) (3525933807/5000000000) (imul_nn (6985661127/10000000000) (1746489379/2500000000) pt42.1 hd16.1 (by norm_num)) (imul_px (-32955049/5000000000) (32955049/5000000000) pt42.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7219517227/10000000000) := sin_encl2 _ (1633/2048) (iadd (7090510801/10000000000) (7219517227/10000000000) (imul_nn (715486223/1000000000) (3577582899/5000000000) pt42.2 hd16.1 (by norm_num)) (imul_px (-64351429/10000000000) (64351429/10000000000) pt42.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (6919751029/10000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (3525933807/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7090510801/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (7219517227/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1586358793/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (103253053/625000000) := imul_nn (1586358793/10000000000) (103253053/625000000) hp16 hc16 (by norm_num)
  have hi16 : (325101123/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (422831077/2500000000) := imul_nn (325101123/2000000000) (422831077/2500000000) hp16 hs16 (by norm_num)
  have hS16 : (718689619/2500000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (476409399/1250000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (489179617/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1404509427/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp110 rp111 h1 h2
  have hx17r : (20136355539536860351/512000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (32233468215337751847/819200000000000000) := imul_nn (20136355539536860351/512000000000000000) (32233468215337751847/819200000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1708867/1048576) (1728701/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3357/2048) (9917/1048576) (by norm_num) hx17
  have hc17r : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-294360197/5000000000) := cos_encl2 _ (3357/2048) (isub (-97182609/1250000000) (-294360197/5000000000) (imul_py (-683105909/10000000000) (-683075357/10000000000) pt45.1 hd17.1 (by norm_num)) (imul_px (-94354963/10000000000) (94354963/10000000000) pt45.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (9983101569/10000000000) := sin_encl2 _ (3357/2048) (iadd (1246216789/1250000000) (9983101569/10000000000) (imul_nn (9976194847/10000000000) (4988320517/5000000000) pt45.2 hd17.1 (by norm_num)) (imul_nx (-1292107/2000000000) (1292107/2000000000) pt45.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-97182609/1250000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-294360197/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1246216789/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (9983101569/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-44111891/2500000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-130687121/10000000000) := imul_px (-44111891/2500000000) (-130687121/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (221313189/1000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2265701097/10000000000) := imul_nn (221313189/1000000000) (2265701097/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (10540277/39062500) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (3680588071/10000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2702311507/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (917552631/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp112 rp113 h1 h2
  have hx18r : (10271297338150415387/256000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (1644187974479742581/40960000000000000) := imul_nn (10271297338150415387/256000000000000000) (1644187974479742581/40960000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2540731/1048576) (2560837/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (2491/1024) (10053/1048576) (by norm_num) hx18
  have hc18r : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3763762771/5000000000) := cos_encl2 _ (2491/1024) (isub (-1530542339/2000000000) (-3763762771/5000000000) (imul_py (-7590293037/10000000000) (-37949721/50000000) pt48.1 hd18.1 (by norm_num)) (imul_px (-31209329/5000000000) (31209329/5000000000) pt48.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6583334941/10000000000) := sin_encl2 _ (2491/1024) (iadd (6437495077/10000000000) (6583334941/10000000000) (imul_nn (3255132701/5000000000) (813820577/1250000000) pt48.2 hd18.1 (by norm_num)) (imul_nx (-2910813/400000000) (2910813/400000000) pt48.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-1530542339/2000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3763762771/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (6437495077/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6583334941/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-13168883/78125000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1621020111/10000000000) := imul_px (-13168883/78125000) (-1621020111/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1386286759/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (362517951/2500000000) := imul_nn (1386286759/10000000000) (362517951/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (7911671/78125000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (51489199/250000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (2044299133/5000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (640035291/1250000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp114 rp115 h1 h2
  have hx19r : (83707455738695971071/2048000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (4187360283248347709/102400000000000000) := imul_nn (83707455738695971071/2048000000000000000) (4187360283248347709/102400000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3327829/1048576) (3348651/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (815/256) (10411/1048576) (by norm_num) hx19
  have hc19r : (-624709361/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1997303887/2000000000) := cos_encl2 _ (815/256) (isub (-624709361/625000000) (-1997303887/2000000000) (imul_py (-9991180837/10000000000) (-4995344187/5000000000) pt51.1 hd19.1 (by norm_num)) (imul_nx (-4168939/10000000000) (4168939/10000000000) pt51.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-519086957/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-320667317/10000000000) := sin_encl2 _ (815/256) (iadd (-519086957/10000000000) (-320667317/10000000000) (imul_py (-209943743/5000000000) (-104966697/2500000000) pt51.2 hd19.1 (by norm_num)) (imul_nx (-99199471/10000000000) (99199471/10000000000) pt51.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-624709361/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-1997303887/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-519086957/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-320667317/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2140181959/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2089661663/10000000000) := imul_px (-2140181959/10000000000) (-2089661663/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (-5557287/500000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-67099073/10000000000) := imul_px (-5557287/500000000) (-67099073/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-1127488071/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-30093703/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1988726263/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (1010636651/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp116 rp117 h1 h2
  have hx20r : (85165672804839630021/2048000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (34082446076233949399/819200000000000000) := imul_nn (85165672804839630021/2048000000000000000) (34082446076233949399/819200000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1018579/262144) (1023789/262144) hx20r (by norm_num)
  have hd20 := dtrig _ (3989/1024) (2605/262144) (by norm_num) hx20
  have hc20r : (-3679082993/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7221764939/10000000000) := cos_encl2 _ (3989/1024) (isub (-3679082993/5000000000) (-7221764939/10000000000) (imul_py (-3645072719/5000000000) (-7289785487/10000000000) pt54.1 hd20.1 (by norm_num)) (imul_nx (-17005137/2500000000) (17005137/2500000000) pt54.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-691742633/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-6772199833/10000000000) := sin_encl2 _ (3989/1024) (iadd (-691742633/1000000000) (-6772199833/10000000000) (imul_py (-6844982067/10000000000) (-26736891/39062500) pt54.2 hd20.1 (by norm_num)) (imul_nx (-72444263/10000000000) (72444263/10000000000) pt54.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-3679082993/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7221764939/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-691742633/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-6772199833/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-191722009/1250000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1470519571/10000000000) := imul_px (-191722009/1250000000) (-1470519571/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-288381181/2000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1378977643/10000000000) := imul_px (-288381181/2000000000) (-1378977643/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2661264143/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-750306637/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2535546621/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (918551403/2500000000) := SI_step 19 hI19 hi20 (by norm_num)
  have e1 := imul_nx (87926559/1250000000) (634129347/5000000000) hM hS20 (by norm_num)
  have e2 := imul_nn (2199800259/625000000) (25513572539/5000000000) hT hI20 (by norm_num)
  have e3 := icmul (-191722009/62500000) (-1470519571/500000000) (((20:ℕ)):ℝ) (by positivity) hr20 (by norm_num)
  have hPR : (653086897/1250000000) ≤ PRe 20 σ t ∧ PRe 20 σ t ≤ (178789159/78125000) := iadd (653086897/1250000000) (178789159/78125000) (iadd (4487527077/1250000000) (13073850943/2500000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-36959475287/10000000000) (-20830534553/10000000000) hT hS20 (by norm_num)
  have f2 := imul_py (-437747153/2500000000) (-594268739/5000000000) hM hI20 (by norm_num)
  have f3 := icmul (-288381181/100000000) (-1378977643/500000000) (((20:ℕ)):ℝ) (by positivity) hi20 (by norm_num)
  have hPI : (-8191384949/10000000000) ≤ PIm 20 σ t ∧ PIm 20 σ t ≤ (9758572159/10000000000) := isub (-8191384949/10000000000) (9758572159/10000000000) (isub (-35770937809/10000000000) (-19079545941/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (10770407/156250000) (571047/7812500) hM hr20 (by norm_num)
  have u2 := imul_px (-10012550953/5000000000) (-2392758509/1250000000) hT hi20 (by norm_num)
  have hY := iadd (-9667897929/5000000000) (-2301390989/1250000000) u1 u2 (by norm_num)
  have v1 := imul_px (-21300989223/10000000000) (-102063967/50000000) hT hr20 (by norm_num)
  have v2 := imul_nx (64639577/1000000000) (687158283/10000000000) hM hi20 (by norm_num)
  have hYI := isub (-10994073753/5000000000) (-2105918917/1000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1931280360819/10000000000) (-1929371740817/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (6506881713/10000000000) (8679962159/10000000000) hT h2s (by norm_num)
  have g1 := imul_nx (14185894523/500000000) (11848606423/400000000) hw hr20 (by norm_num)
  have g2 := imul_px (-125156887/1000000000) (-22432111/250000000) hwi hi20 (by norm_num)
  have hZ := iadd (28246632159/1000000000) (59063575227/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-1331311827/10000000000) (-95684969/1000000000) hwi hr20 (by norm_num)
  have g4 := imul_nx (133028024781/5000000000) (8702264239/312500000) hw hi20 (by norm_num)
  have hZI := isub (-11192150699/400000000) (-66753224813/2500000000) g3 g4 (by norm_num)
  have hPR2 : (7803601069/5000000000) ≤ PRe2 20 σ t ∧ PRe2 20 σ t ≤ (4222925179/1250000000) := PRe2_encl 20 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (293090151/2500000000) ≤ PIm2 20 σ t ∧ PIm2 20 σ t ≤ (9820046083/5000000000) := PIm2_encl 20 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (7803601069/5000000000)^2 ≤ PRe2 20 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (293090151/2500000000)^2 ≤ PIm2 20 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 20 σ t (67/128) (17/32) (56885/4096) (1748567/8388608) (7803601069/5000000000) (293090151/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp20.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile3 (σ t : ℝ) (h1 : (67/128) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (56885/4096) ≤ t) (h4 : t ≤ (3557/256)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (56885/4096) ≤ t ∧ t ≤ (3557/256) := ⟨h3, h4⟩
  have hM : (-61/128) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (2918029/4194304) := rpow_mid 2 (by norm_num) rp80 rp81 h1 h2
  have hx2r : (3942967736609951139/409600000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (1232762260627443269/128000000000000000) := imul_nn (3942967736609951139/409600000000000000) (1232762260627443269/128000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3505599/1048576) (3510849/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (1713/512) (2625/1048576) (by norm_num) hx2
  have hc2r : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9787311787/10000000000) := cos_encl2 _ (1713/512) (isub (-9797491047/10000000000) (-9787311787/10000000000) (imul_py (-244810419/250000000) (-4896193037/5000000000) pt60.1 hd2.1 (by norm_num)) (imul_nx (-5074287/10000000000) (5074287/10000000000) pt60.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2002441127/10000000000) := sin_encl2 _ (1713/512) (iadd (-256434507/1250000000) (-2002441127/10000000000) (imul_py (-253370221/1250000000) (-405391083/2000000000) pt60.2 hd2.1 (by norm_num)) (imul_nx (-1532143/625000000) (1532143/625000000) pt60.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-9797491047/10000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-9787311787/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-256434507/1250000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-2002441127/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1363247061/2000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6772377287/10000000000) := imul_px (-1363247061/2000000000) (-6772377287/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1427237183/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-346399683/2500000000) := imul_px (-1427237183/10000000000) (-346399683/2500000000) hp2 hs2 (by norm_num)
  have hS2 : (636752939/2000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3227622713/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1427237183/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-346399683/2500000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4720053/8388608) := rpow_mid 3 (by norm_num) rp82 rp83 h1 h2
  have hx3r : (6249456004083242053/409600000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (3907763910795629443/256000000000000000) := imul_nn (6249456004083242053/409600000000000000) (3907763910795629443/256000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2821811/1048576) (2829645/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (5519/2048) (3917/1048576) (by norm_num) hx3
  have hc3r : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9002277713/10000000000) := cos_encl2 _ (5519/2048) (isub (-2258654929/2500000000) (-9002277713/10000000000) (imul_py (-9018480177/10000000000) (-2254604313/2500000000) pt61.1 hd3.1 (by norm_num)) (imul_px (-16139539/10000000000) (16139539/10000000000) pt61.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4354223061/10000000000) := sin_encl2 _ (5519/2048) (iadd (857363017/2000000000) (4354223061/10000000000) (imul_nn (540063/1250000) (2160267073/5000000000) pt61.2 hd3.1 (by norm_num)) (imul_nx (-6737783/2000000000) (6737783/2000000000) pt61.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-2258654929/2500000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-9002277713/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (857363017/2000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4354223061/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-5083547103/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2511028471/5000000000) := imul_px (-5083547103/10000000000) (-2511028471/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (2391464709/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (98000353/400000000) := imul_nn (2391464709/10000000000) (98000353/400000000) hp3 hs3 (by norm_num)
  have hS3 : (-237472801/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1794434229/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (482113763/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1064410093/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (2008239/4194304) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (4060217/8388608) := rpow_mid 4 (by norm_num) rp84 rp85 h1 h2
  have hx4r : (7885935473225192583/409600000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (246552452125330723/12800000000000000) := imul_nn (7885935473225192583/409600000000000000) (246552452125330723/12800000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (211325/524288) (216195/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (835/2048) (2435/524288) (by norm_num) hx4
  have hc4r : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (367948349/400000000) := cos_encl2 _ (835/2048) (isub (1145222313/1250000000) (367948349/400000000) (imul_nn (2295048527/2500000000) (9180293121/10000000000) pt62.1 hd4.1 (by norm_num)) (imul_px (-4603901/2500000000) (4603901/2500000000) pt62.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (801552429/2000000000) := sin_encl2 _ (835/2048) (iadd (3922445583/10000000000) (801552429/2000000000) (imul_nn (3965082481/10000000000) (3965125247/10000000000) pt62.2 hd4.1 (by norm_num)) (imul_px (-21318449/5000000000) (21318449/5000000000) pt62.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (1145222313/1250000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (367948349/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (3922445583/10000000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (801552429/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1096668297/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (556539797/1250000000) := imul_nn (1096668297/2500000000) (556539797/1250000000) hp4 hc4 (by norm_num)
  have hi4 : (375614557/2000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (242477417/1250000000) := imul_nn (375614557/2000000000) (242477417/1250000000) hp4 hs4 (by norm_num)
  have hS4 : (124344539/500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2657884147/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (2842300311/10000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3004229429/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (3567483/8388608) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7225251/16777216) := rpow_mid 5 (by norm_num) rp86 rp87 h1 h2
  have hx5r : (18310575129752140959/819200000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (572477065453125943/25600000000000000) := imul_nn (18310575129752140959/819200000000000000) (572477065453125943/25600000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3671919/1048576) (3683473/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (7183/2048) (5777/1048576) (by norm_num) hx5
  have hc5r : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9318778741/10000000000) := cos_encl2 _ (7183/2048) (isub (-9358327121/10000000000) (-9318778741/10000000000) (imul_py (-2334655949/2500000000) (-4669241033/5000000000) pt63.1 hd5.1 (by norm_num)) (imul_nx (-788133/400000000) (788133/400000000) pt63.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-11015067/31250000) := sin_encl2 _ (7183/2048) (iadd (-906943927/2500000000) (-11015067/31250000) (imul_py (-3576325713/10000000000) (-715254287/2000000000) pt63.2 hd5.1 (by norm_num)) (imul_nx (-10289999/2000000000) (10289999/2000000000) pt63.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9358327121/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9318778741/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-906943927/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-11015067/31250000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4030243301/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-123845729/312500000) := imul_px (-4030243301/10000000000) (-123845729/312500000) hp5 hc5 (by norm_num)
  have hi5 : (-312466503/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1499025889/10000000000) := imul_px (-312466503/2000000000) (-1499025889/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1543352521/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1305179181/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (319991949/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (75260177/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6476299/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6567597/16777216) := rpow_mid 6 (by norm_num) rp88 rp89 h1 h2
  have hx6r : (20384847481396955617/819200000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (1274657686409471473/51200000000000000) := imul_nn (20384847481396955617/819200000000000000) (1274657686409471473/51200000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3163539/524288) (3169901/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (6185/1024) (3181/524288) (by norm_num) hx6
  have hc6r : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4860230201/5000000000) := cos_encl2 _ (6185/1024) (isub (9691066909/10000000000) (4860230201/5000000000) (imul_nn (2426418583/2500000000) (9705852979/10000000000) pt64.1 hd6.1 (by norm_num)) (imul_nx (-14607423/10000000000) (14607423/10000000000) pt64.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-469728543/2000000000) := sin_encl2 _ (6185/1024) (iadd (-308307901/1250000000) (-469728543/2000000000) (imul_py (-2407575119/10000000000) (-601882701/2500000000) pt64.2 hd6.1 (by norm_num)) (imul_px (-58888089/10000000000) (58888089/10000000000) pt64.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9691066909/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4860230201/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-308307901/1250000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-469728543/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3740921433/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3805164491/10000000000) := imul_nn (3740921433/10000000000) (3805164491/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-965519927/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-113327149/1250000000) := imul_px (-965519927/10000000000) (-113327149/1250000000) hp6 hs6 (by norm_num)
  have hS6 : (137348057/625000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (249998531/1000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (314447869/10000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (149646587/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5967073/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (6058485/16777216) := rpow_mid 7 (by norm_num) rp90 rp91 h1 h2
  have hx7r : (22138619765791669883/819200000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (1730400600048229407/64000000000000000) := imul_nn (22138619765791669883/819200000000000000) (1730400600048229407/64000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1983841/1048576) (1997471/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (243/128) (6815/1048576) (by norm_num) hx7
  have hc7r : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1578251137/5000000000) := cos_encl2 _ (243/128) (isub (-3279641337/10000000000) (-1578251137/5000000000) (imul_py (-321810579/1000000000) (-3218037821/10000000000) pt65.1 hd7.1 (by norm_num)) (imul_px (-61535547/10000000000) (61535547/10000000000) pt65.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (296529879/312500000) := sin_encl2 _ (243/128) (iadd (2361731337/2500000000) (296529879/312500000) (imul_nn (9467840753/10000000000) (9468040723/10000000000) pt65.2 hd7.1 (by norm_num)) (imul_nx (-4183081/2000000000) (4183081/2000000000) pt65.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-3279641337/10000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1578251137/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (2361731337/2500000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (296529879/312500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-592161949/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-561329111/5000000000) := imul_px (-592161949/5000000000) (-561329111/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (3359943221/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (685318689/2000000000) := imul_nn (3359943221/10000000000) (685318689/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (506622507/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (86082943/625000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (367439109/1000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4025179793/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5558443/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2824743/8388608) := rpow_mid 8 (by norm_num) rp92 rp93 h1 h2
  have hx8r : (23657806419680856677/819200000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (7396573563758345939/256000000000000000) := imul_nn (23657806419680856677/819200000000000000) (7396573563758345939/256000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (245525/65536) (246443/65536) hx8r (by norm_num)
  have hd8 := dtrig _ (7687/2048) (459/65536) (by norm_num) hx8
  have hc8r : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8145581999/10000000000) := cos_encl2 _ (7687/2048) (isub (-8226237013/10000000000) (-8145581999/10000000000) (imul_py (-4093004947/5000000000) (-4092904559/5000000000) pt66.1 hd8.1 (by norm_num)) (imul_nx (-40227119/10000000000) (40227119/10000000000) pt66.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5686152289/10000000000) := sin_encl2 _ (7687/2048) (iadd (-725119907/1250000000) (-5686152289/10000000000) (imul_py (-5743626209/10000000000) (-717935667/1250000000) pt66.2 hd8.1 (by norm_num)) (imul_nx (-57333047/10000000000) (57333047/10000000000) pt66.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8226237013/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8145581999/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-725119907/1250000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5686152289/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-692516727/2500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2698704793/10000000000) := imul_px (-692516727/2500000000) (-2698704793/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-488347383/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-376774709/2000000000) := imul_px (-488347383/2500000000) (-376774709/2000000000) hp8 hs8 (by norm_num)
  have hS8 : (-878410947/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-264275541/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (860500779/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (267663281/1250000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (326331/1048576) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5311703/16777216) := rpow_mid 9 (by norm_num) rp94 rp95 h1 h2
  have hx9r : (6249456004085881517/204800000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (7815527821588103827/256000000000000000) := imul_nn (6249456004085881517/204800000000000000) (7815527821588103827/256000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2821811/524288) (2829645/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (5519/1024) (3917/524288) (by norm_num) hx9
  have hc9r : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (6324818583/10000000000) := cos_encl2 _ (5519/1024) (isub (3104100203/5000000000) (6324818583/10000000000) (imul_nn (195825689/312500000) (6266596941/10000000000) pt67.1 hd9.1 (by norm_num)) (imul_nx (-29110821/5000000000) (29110821/5000000000) pt67.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3872947271/5000000000) := sin_encl2 _ (5519/1024) (iadd (-1567949717/2000000000) (-3872947271/5000000000) (imul_py (-7792930309/10000000000) (-3896356409/5000000000) pt67.2 hd9.1 (by norm_num)) (imul_px (-11704569/2500000000) (11704569/2500000000) pt67.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (3104100203/5000000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (6324818583/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1567949717/2000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-3872947271/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (386415147/2000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (500612823/2500000000) := imul_nn (386415147/2000000000) (500612823/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-1241040709/5000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2410626899/10000000000) := imul_px (-1241040709/5000000000) (-2410626899/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (175253841/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (681073587/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-38053993/500000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (-269320651/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2468537/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (628337/2097152) := rpow_mid 10 (by norm_num) rp96 rp97 h1 h2
  have hx10r : (2619651060298261247/81920000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (4095147587891497233/128000000000000000) := imul_nn (2619651060298261247/81920000000000000) (4095147587891497233/128000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (294769/524288) (302735/524288) hx10r (by norm_num)
  have hd10 := dtrig _ (1167/2048) (3983/524288) (by norm_num) hx10
  have hc10r : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4230471317/5000000000) := cos_encl2 _ (1167/2048) (isub (4189365389/5000000000) (4230471317/5000000000) (imul_nn (4209857609/5000000000) (4209979097/5000000000) pt68.1 hd10.1 (by norm_num)) (imul_px (-1024611/250000000) (1024611/250000000) pt68.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5458806667/10000000000) := sin_encl2 _ (1167/2048) (iadd (5330718653/10000000000) (5458806667/10000000000) (imul_nn (269734241/500000000) (10789681/20000000) pt68.2 hd10.1 (by norm_num)) (imul_px (-63966167/10000000000) (63966167/10000000000) pt68.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4189365389/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (4230471317/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (5330718653/10000000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (5458806667/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (616407601/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2535020501/10000000000) := imul_nn (616407601/2500000000) (2535020501/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (49021379/312500000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (817768623/5000000000) := imul_nn (49021379/312500000) (817768623/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (528176849/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (402011761/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (201901067/2500000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (273243319/2000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1173329/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (597759/2097152) := rpow_mid 11 (by norm_num) rp98 rp99 h1 h2
  have hx11r : (13640427259308203309/409600000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (8529313485346978491/256000000000000000) := imul_nn (13640427259308203309/409600000000000000) (8529313485346978491/256000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1977503/1048576) (1994593/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (3879/2048) (8545/1048576) (by norm_num) hx11
  have hc11r : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1549545409/5000000000) := cos_encl2 _ (3879/2048) (isub (-1626869103/5000000000) (-1549545409/5000000000) (imul_py (-3176467249/10000000000) (-127054471/400000000) pt69.1 hd11.1 (by norm_num)) (imul_px (-77270957/10000000000) (77270957/10000000000) pt69.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (475398841/500000000) := sin_encl2 _ (3879/2048) (iadd (4727945487/5000000000) (475398841/500000000) (imul_nn (9481776473/10000000000) (9482091321/10000000000) pt69.2 hd11.1 (by norm_num)) (imul_nx (-25885499/10000000000) (25885499/10000000000) pt69.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-1626869103/5000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1549545409/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (4727945487/5000000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (475398841/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-927425049/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-27092197/312500000) := imul_px (-927425049/10000000000) (-27092197/312500000) hp11 hc11 (by norm_num)
  have hi11 : (2645223403/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (33876173/125000000) := imul_nn (2645223403/10000000000) (33876173/125000000) hp11 hs11 (by norm_num)
  have hS11 : (428364799/2500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (293642973/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3452827671/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (815262087/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2240653/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2284579/8388608) := rpow_mid 12 (by norm_num) rp100 rp101 h1 h2
  have hx12r : (28270782954627415751/819200000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (8838812953299092401/256000000000000000) := imul_nn (28270782954627415751/819200000000000000) (8838812953299092401/256000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3244611/1048576) (3261885/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (3177/1024) (8637/1048576) (by norm_num) hx12
  have hc12r : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9988820099/10000000000) := cos_encl2 _ (3177/1024) (isub (-9995591037/10000000000) (-9988820099/10000000000) (imul_py (-1998475011/2000000000) (-9992036081/10000000000) pt70.1 hd12.1 (by norm_num)) (imul_px (-1607991/5000000000) (1607991/5000000000) pt70.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (472742691/10000000000) := sin_encl2 _ (3177/1024) (iadd (61623471/2000000000) (472742691/10000000000) (imul_nn (1952117/50000000) (195218323/5000000000) pt70.2 hd12.1 (by norm_num)) (imul_nx (-16461209/2000000000) (16461209/2000000000) pt70.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9995591037/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-9988820099/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (61623471/2000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (472742691/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-544445929/2000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-333510037/1250000000) := imul_px (-544445929/2000000000) (-333510037/1250000000) hp12 hc12 (by norm_num)
  have hi12 : (16460039/2000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (64374091/5000000000) := imul_nn (16460039/2000000000) (64374091/5000000000) hp12 hs12 (by norm_num)
  have hS12 : (-1008770449/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (-4983383/156250000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1767563933/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (4205058617/10000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (536843/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2190839/8388608) := rpow_mid 13 (by norm_num) rp102 rp103 h1 h2
  have hx13r : (29181428839829234823/819200000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (912352486449386351/25600000000000000) := imul_nn (29181428839829234823/819200000000000000) (912352486449386351/25600000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4410165/1048576) (4427979/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8631/2048) (8907/1048576) (by norm_num) hx13
  have hc13r : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-940438223/2000000000) := cos_encl2 _ (8631/2048) (isub (-4851613681/10000000000) (-940438223/2000000000) (imul_py (-4776988569/10000000000) (-4776816227/10000000000) pt71.1 hd13.1 (by norm_num)) (imul_nx (-9328139/1250000000) (9328139/1250000000) pt71.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8744342001/10000000000) := sin_encl2 _ (8631/2048) (iadd (-1765162807/2000000000) (-8744342001/10000000000) (imul_py (-2196309123/2500000000) (-1098114943/1250000000) pt71.2 hd13.1 (by norm_num)) (imul_nx (-40577543/10000000000) (40577543/10000000000) pt71.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-4851613681/10000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-940438223/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-1765162807/2000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8744342001/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-158385999/1250000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1203698341/10000000000) := imul_px (-158385999/1250000000) (-1203698341/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-288127923/1250000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2238435169/10000000000) := imul_px (-288127923/1250000000) (-2238435169/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2275858441/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1522634853/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (615052241/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (245827931/1250000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (4128945/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4214963/16777216) := rpow_mid 14 (by norm_num) rp104 rp105 h1 h2
  have hx14r : (375306940487776483/10240000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (1173390865180581583/32000000000000000) := imul_nn (375306940487776483/10240000000000000) (1173390865180581583/32000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (5489043/1048576) (5507693/1048576) hx14r (by norm_num)
  have hd14 := dtrig _ (10739/2048) (9325/1048576) (by norm_num) hx14
  have hc14r : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (5142902451/10000000000) := cos_encl2 _ (10739/2048) (isub (2494678371/5000000000) (5142902451/10000000000) (imul_nn (5066029429/10000000000) (1266557441/2500000000) pt72.1 hd14.1 (by norm_num)) (imul_nx (-76672687/10000000000) (76672687/10000000000) pt72.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2144070531/2500000000) := sin_encl2 _ (10739/2048) (iadd (-8666731147/10000000000) (-2144070531/2500000000) (imul_py (-8621677099/10000000000) (-2155334043/2500000000) pt72.2 hd14.1 (by norm_num)) (imul_px (-1407939/312500000) (1407939/312500000) pt72.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (2494678371/5000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (5142902451/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-8666731147/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-2144070531/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (306975537/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1292058441/10000000000) := imul_nn (306975537/2500000000) (1292058441/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-54433869/250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-527664977/2500000000) := imul_px (-54433869/250000000) (-527664977/2500000000) hp14 hs14 (by norm_num)
  have hS14 : (-1047956293/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-57644103/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-473625139/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (-7201823/500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3980349/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (2032731/8388608) := rpow_mid 15 (by norm_num) rp106 rp107 h1 h2
  have hx15r : (30809487137929160167/819200000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (37627088145795863/1000000000000000) := imul_nn (30809487137929160167/819200000000000000) (37627088145795863/1000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (3246983/524288) (3256441/524288) hx15r (by norm_num)
  have hd15 := dtrig _ (6351/1024) (4729/524288) (by norm_num) hx15
  have hc15r : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4987242251/5000000000) := cos_encl2 _ (6351/1024) (isub (9959476231/10000000000) (4987242251/5000000000) (imul_nn (9966777639/10000000000) (4983591547/5000000000) pt73.1 hd15.1 (by norm_num)) (imul_nx (-228169/312500000) (228169/312500000) pt73.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-719546599/10000000000) := sin_encl2 _ (6351/1024) (iadd (-899384557/10000000000) (-719546599/10000000000) (imul_py (-809482043/10000000000) (-809449113/10000000000) pt73.2 hd15.1 (by norm_num)) (imul_px (-44951257/5000000000) (44951257/5000000000) pt73.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9959476231/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (4987242251/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-899384557/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-719546599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2362858727/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1208510629/5000000000) := imul_nn (2362858727/10000000000) (1208510629/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-217939243/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-170710479/10000000000) := imul_px (-217939243/10000000000) (-170710479/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (657451217/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1093222423/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1165189521/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (-314746939/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3846191/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (3930417/16777216) := rpow_mid 16 (by norm_num) rp108 rp109 h1 h2
  have hx16r : (15771870946455652717/409600000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (2465524521252521133/64000000000000000) := imul_nn (15771870946455652717/409600000000000000) (2465524521252521133/64000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (845301/1048576) (864779/1048576) hx16r (by norm_num)
  have hd16 := dtrig _ (835/1024) (9739/1048576) (by norm_num) hx16
  have hc16r : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6923173669/10000000000) := cos_encl2 _ (835/1024) (isub (1696910837/2500000000) (6923173669/10000000000) (imul_nn (6855260661/10000000000) (1713889089/2500000000) pt74.1 hd16.1 (by norm_num)) (imul_px (-67617313/10000000000) (67617313/10000000000) pt74.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835968919/2500000000) := sin_encl2 _ (835/1024) (iadd (7216215123/10000000000) (1835968919/2500000000) (imul_nn (3639944197/5000000000) (1456040481/2000000000) pt74.2 hd16.1 (by norm_num)) (imul_px (-63673271/10000000000) (63673271/10000000000) pt74.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (1696910837/2500000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (6923173669/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (7216215123/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (1835968919/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (311214599/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (810949787/5000000000) := imul_nn (311214599/2000000000) (810949787/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (827161719/5000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (17204579/100000000) := imul_nn (827161719/5000000000) (17204579/100000000) hp16 hs16 (by norm_num)
  have hS16 : (2870975429/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (190417221/500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (489133917/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1405710961/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3724291/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1903825/8388608) := rpow_mid 17 (by norm_num) rp110 rp111 h1 h2
  have hx17r : (8058367053829218763/204800000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (10077739864811143827/256000000000000000) := imul_nn (8058367053829218763/204800000000000000) (10077739864811143827/256000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1728433/1048576) (1748047/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3395/2048) (9807/1048576) (by norm_num) hx17
  have hc17r : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-774879417/10000000000) := cos_encl2 _ (3395/2048) (isub (-240316233/2500000000) (-774879417/10000000000) (imul_py (-868091159/10000000000) (-86805319/1000000000) pt75.1 hd17.1 (by norm_num)) (imul_px (-93173773/10000000000) (93173773/10000000000) pt75.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1246296077/1250000000) := sin_encl2 _ (3395/2048) (iadd (1244211867/1250000000) (1246296077/1250000000) (imul_nn (9961813919/10000000000) (9962249633/10000000000) pt75.2 hd17.1 (by norm_num)) (imul_nx (-8118983/10000000000) (8118983/10000000000) pt75.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-240316233/2500000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (-774879417/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (1244211867/1250000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1246296077/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-109081281/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (-4300291/250000000) := imul_px (-109081281/5000000000) (-4300291/250000000) hp17 hc17 (by norm_num)
  have hi17 : (2209571389/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2262811307/10000000000) := imul_nn (2209571389/10000000000) (2262811307/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2652812867/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (181816639/500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1349352653/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (917130567/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3612901/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3695417/16777216) := rpow_mid 18 (by norm_num) rp112 rp113 h1 h2
  have hx18r : (4110469936196745431/102400000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (514052617141992121/12800000000000000) := imul_nn (4110469936196745431/102400000000000000) (514052617141992121/12800000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (2560689/1048576) (2580815/1048576) hx18r (by norm_num)
  have hd18 := dtrig _ (5021/2048) (10063/1048576) (by norm_num) hx18
  have hc18r : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-306058091/400000000) := cos_encl2 _ (5021/2048) (isub (-7773972173/10000000000) (-306058091/400000000) (imul_py (-1928222453/2500000000) (-1928133659/2500000000) pt76.1 hd18.1 (by norm_num)) (imul_px (-61082361/10000000000) (61082361/10000000000) pt76.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6438870449/10000000000) := sin_encl2 _ (5021/2048) (iadd (1258107769/2000000000) (6438870449/10000000000) (imul_nn (6364558097/10000000000) (6364851197/10000000000) pt76.2 hd18.1 (by norm_num)) (imul_nx (-18504813/2500000000) (18504813/2500000000) pt76.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7773972173/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-306058091/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1258107769/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (6438870449/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-214040793/1250000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-823853599/5000000000) := imul_px (-214040793/1250000000) (-823853599/5000000000) hp18 hc18 (by norm_num)
  have hi18 : (1354640369/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (709125737/5000000000) := imul_nn (1354640369/10000000000) (709125737/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (940486523/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (994312791/5000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (162133827/400000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2543386871/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3510603/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (898075/4194304) := rpow_mid 19 (by norm_num) rp114 rp115 h1 h2
  have hx19r : (33498882265965882123/819200000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (1309171181112276769/32000000000000000) := imul_nn (33498882265965882123/819200000000000000) (1309171181112276769/32000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1673935/524288) (1684273/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (6559/2048) (5169/524288) (by norm_num) hx19
  have hc19r : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4987437071/5000000000) := cos_encl2 _ (6559/2048) (isub (-4993694273/5000000000) (-4987437071/5000000000) (imul_py (-1247671737/1250000000) (-1247611099/1250000000) pt77.1 hd19.1 (by norm_num)) (imul_nx (-120293/200000000) (120293/200000000) pt77.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-102324947/2000000000) := sin_encl2 _ (6559/2048) (iadd (-44279301/625000000) (-102324947/2000000000) (imul_py (-610061601/10000000000) (-12200639/200000000) pt77.2 hd19.1 (by norm_num)) (imul_nx (-19681443/2000000000) (19681443/2000000000) pt77.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-4993694273/5000000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-4987437071/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (-44279301/625000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (-102324947/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1069238659/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-417444981/2000000000) := imul_px (-1069238659/5000000000) (-417444981/2000000000) hp19 hc19 (by norm_num)
  have hi19 : (-1896197/125000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (-107056577/10000000000) := imul_px (-1896197/125000000) (-107056577/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-239598159/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (-98599323/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (780329983/2000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (995943433/2000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (427029/2097152) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (1748567/8388608) := rpow_mid 20 (by norm_num) rp116 rp117 h1 h2
  have hx20r : (34082446076213038473/819200000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (10655819697034733059/256000000000000000) := imul_nn (34082446076213038473/819200000000000000) (10655819697034733059/256000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (2047571/524288) (2058157/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (8019/2048) (5293/524288) (by norm_num) hx20
  have hc20r : (-1444444813/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7080732341/10000000000) := cos_encl2 _ (8019/2048) (isub (-1444444813/2000000000) (-7080732341/10000000000) (imul_py (-715166043/1000000000) (-893911997/1250000000) pt78.1 hd20.1 (by norm_num)) (imul_nx (-14112727/2000000000) (14112727/2000000000) pt78.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-882718283/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3458494759/5000000000) := sin_encl2 _ (8019/2048) (iadd (-882718283/1250000000) (-3458494759/5000000000) (imul_py (-6989545987/10000000000) (-1397837959/2000000000) pt78.2 hd20.1 (by norm_num)) (imul_nx (-72200277/10000000000) (72200277/10000000000) pt78.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-1444444813/2000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7080732341/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-882718283/1250000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3458494759/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-3763599/25000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-1441802049/10000000000) := imul_px (-3763599/25000000) (-1441802049/10000000000) hp20 hc20 (by norm_num)
  have hi20 : (-1437489/9765625) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-281692039/2000000000) := imul_px (-1437489/9765625) (-281692039/2000000000) hp20 hs20 (by norm_num)
  have hS20 : (-540686079/2000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-385100343/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2429661179/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (357125697/1000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (1664411/8388608) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3408953/16777216) := rpow_mid 21 (by norm_num) rp118 rp119 h1 h2
  have hx21r : (34637531773968666337/819200000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (67683539443658789/1600000000000000) := imul_nn (34637531773968666337/819200000000000000) (67683539443658789/1600000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (1201413/262144) (1206779/262144) hx21r (by norm_num)
  have hd21 := dtrig _ (9407/2048) (2683/262144) (by norm_num) hx21
  have hc21r : (-258015991/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1086771791/10000000000) := cos_encl2 _ (9407/2048) (isub (-258015991/2000000000) (-1086771791/10000000000) (imul_py (-1188456997/10000000000) (-1188394749/10000000000) pt79.1 hd21.1 (by norm_num)) (imul_nx (-50811479/5000000000) (50811479/5000000000) pt79.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9941291011/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1983288729/2000000000) := sin_encl2 _ (9407/2048) (iadd (-9941291011/10000000000) (-1983288729/2000000000) (imul_py (-1241140919/1250000000) (-1241075913/1250000000) pt79.2 hd21.1 (by norm_num)) (imul_nx (-12163659/10000000000) (12163659/10000000000) pt79.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-258015991/2000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1086771791/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9941291011/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-1983288729/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-52426123/2000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-107814963/5000000000) := imul_px (-52426123/2000000000) (-107814963/5000000000) hp21 hc21 (by norm_num)
  have hi21 : (-2019965281/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-24594423/125000000) := imul_px (-2019965281/10000000000) (-24594423/125000000) hp21 hs21 (by norm_num)
  have hS21 : (-296556101/1000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-878015649/5000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (204847949/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (160370313/1000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (82313967/1000000000) (1413275169/10000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (227593273/400000000) (2785337907/1250000000) hT hI21 (by norm_num)
  have e3 := icmul (-1100948583/2000000000) (-2264114223/5000000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (50411429/500000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (19167749979/10000000000) := iadd (50411429/500000000) (19167749979/10000000000) (iadd (1302594299/2000000000) (947839137/400000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-643829377/156250000) (-3048457043/1250000000) hT hS21 (by norm_num)
  have f2 := imul_py (-764264773/10000000000) (-24005619/1250000000) hM hI21 (by norm_num)
  have f3 := icmul (-42419270901/10000000000) (-516482883/125000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (38199433/1250000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (1879587933/1000000000) := isub (38199433/1250000000) (1879587933/1000000000) (isub (-5126629397/1250000000) (-23623391571/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (67/128) ≤ σ ∧ σ ≤ (17/32) := ⟨h1, h2⟩
  have h2s : (3/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/16) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (101076527/10000000000) (62460811/5000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-28066470721/10000000000) (-136626343/50000000) hT hi21 (by norm_num)
  have hY := iadd (-13982697097/5000000000) (-13600173489/5000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1821091011/5000000000) (-748663839/2500000000) hT hr21 (by norm_num)
  have v2 := imul_nx (461145431/5000000000) (192527941/2000000000) hM hi21 (by norm_num)
  have hYI := isub (-4604821727/10000000000) (-1958473109/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1265869141/5000000000) (-2453613281/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-386622344971/2000000000) (-1931202235817/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3254985809/5000000000) (542755127/625000000) hT h2s (by norm_num)
  have g1 := imul_nx (130132811/31250000) (5067277653/1000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-1754154421/10000000000) (-256174393/2000000000) hwi hi21 (by norm_num)
  have hZ := iadd (39888345099/10000000000) (9878380913/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-227636377/10000000000) (-140374469/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (379974437489/10000000000) (390481856851/10000000000) hw hi21 (by norm_num)
  have hZI := isub (-97677373307/2500000000) (-190057405979/5000000000) g3 g4 (by norm_num)
  have hPR2 : (115364759/78125000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (16673223349/5000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (178408519/2500000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (4897474521/2500000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (115364759/78125000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (178408519/2500000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (67/128) (17/32) (3557/256) (3408953/16777216) (115364759/78125000) (178408519/2500000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile4 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp121 rp122 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt120.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt120.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt120.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt120.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-852539917/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6772183307/10000000000) := imul_px (-852539917/1250000000) (-6772183307/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1232192617/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-232358089/2000000000) := imul_px (-1232192617/10000000000) (-232358089/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (397460083/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3227816693/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1232192617/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-232358089/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp124 rp125 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt123.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt123.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt123.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt123.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4930981099/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-2424878677/5000000000) := imul_px (-4930981099/10000000000) (-2424878677/5000000000) hp3 hc3 (by norm_num)
  have hi3 : (3233677/12500000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1341116413/5000000000) := imul_nn (3233677/12500000) (1341116413/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-350260087/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1621940661/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1354748983/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1520442381/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp127 rp128 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt126.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt126.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt126.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt126.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (17747703/40000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4516102033/10000000000) := imul_nn (17747703/40000000) (4516102033/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (1573999687/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (41892321/250000000) := imul_nn (1573999687/10000000000) (41892321/250000000) hp4 hs4 (by norm_num)
  have hS4 : (537125063/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (723540343/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (292874867/1000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3196135221/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp130 rp131 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt129.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt129.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt129.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt129.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2040021337/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-4002530971/10000000000) := imul_px (-2040021337/5000000000) (-4002530971/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1287640987/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-237103089/2000000000) := imul_px (-1287640987/10000000000) (-237103089/2000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1394417359/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1108369599/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1641107683/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (15707967/78125000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp133 rp134 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt132.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt132.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt132.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt132.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3599062221/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (735769571/2000000000) := imul_nn (3599062221/10000000000) (735769571/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1257040513/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-115375613/1000000000) := imul_px (-1257040513/10000000000) (-115375613/1000000000) hp6 hs6 (by norm_num)
  have hS6 : (1102322431/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (160654891/625000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (38406717/1000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (428431823/5000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp136 rp137 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt135.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt135.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt135.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt135.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-452077639/5000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-802951069/10000000000) := imul_px (-452077639/5000000000) (-802951069/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (677585799/2000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (692449073/2000000000) := imul_nn (677585799/2000000000) (692449073/2000000000) hp7 hs7 (by norm_num)
  have hS7 : (81280599/625000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1767527187/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (754399233/2000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4319109011/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp139 rp140 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt138.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt138.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt138.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt138.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-361743207/1250000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-560413321/2000000000) := imul_px (-361743207/1250000000) (-560413321/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-13226523/78125000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-793729247/5000000000) := imul_px (-13226523/78125000) (-793729247/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-199182009/1250000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-517269709/5000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2079001221/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2731650517/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp142 rp143 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt141.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt141.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt141.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt141.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (823354893/5000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (218920081/1250000000) := imul_nn (823354893/5000000000) (218920081/1250000000) hp9 hc9 (by norm_num)
  have hi9 : (-524613731/2000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1264455663/5000000000) := imul_px (-524613731/2000000000) (-1264455663/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (26626857/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (71682123/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-272033717/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (202739191/10000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp145 rp146 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt144.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt144.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt144.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt144.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (31938203/125000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2642366977/10000000000) := imul_nn (31938203/125000000) (2642366977/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (159089601/1250000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (275143609/2000000000) := imul_nn (159089601/1250000000) (275143609/2000000000) hp10 hs10 (by norm_num)
  have hS10 : (1304154977/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3359188207/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (364324687/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (394614309/2500000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp148 rp149 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt147.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt147.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt147.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt147.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-81796167/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-55718159/1000000000) := imul_px (-81796167/1250000000) (-55718159/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (2669364139/10000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2739567769/10000000000) := imul_nn (2669364139/10000000000) (2739567769/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (976970309/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2802006617/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (3398013513/10000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (863605001/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp151 rp152 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt150.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt150.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt150.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt150.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2649217067/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-103417301/400000000) := imul_px (-2649217067/10000000000) (-103417301/400000000) hp12 hc12 (by norm_num)
  have hi12 : (16856461/500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (430745047/10000000000) := imul_nn (16856461/500000000) (430745047/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-695276449/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (54143523/2500000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3735142733/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1187192513/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp154 rp155 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (18177796096323265113/512000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (540201/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4203/1024) (2217/131072) (by norm_num) hx13
  have hc13r : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348235267/625000000) := cos_encl2 _ (4203/1024) (isub (-1170052963/2000000000) (-348235267/625000000) (imul_py (-713927881/1250000000) (-5710606039/10000000000) pt153.1 hd13.1 (by norm_num)) (imul_nx (-138841767/10000000000) (138841767/10000000000) pt153.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8110731309/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8305115741/10000000000) (-8110731309/10000000000) (imul_py (-8208510631/10000000000) (-8207336419/10000000000) pt153.2 hd13.1 (by norm_num)) (imul_nx (-9660511/1000000000) (9660511/1000000000) pt153.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-348235267/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8110731309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1497591673/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1398000657/10000000000) := imul_px (-1497591673/10000000000) (-1398000657/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2126001569/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2035047993/10000000000) := imul_px (-2126001569/10000000000) (-2035047993/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1096434061/5000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-236285313/2000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (402285291/2500000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2713722059/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp157 rp158 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (74883251727858313/2048000000000000) := imul_nn (233787491187208573/6400000000000000) (74883251727858313/2048000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670219/131072) (674805/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (2293/131072) (by norm_num) hx14
  have hc14r : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4223479657/10000000000) := cos_encl2 _ (2627/512) (isub (487895591/1250000000) (4223479657/10000000000) (imul_nn (1015752819/2500000000) (4063633109/10000000000) pt156.1 hd14.1 (by norm_num)) (imul_nx (-39961637/2500000000) (39961637/2500000000) pt156.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-566539227/625000000) := sin_encl2 _ (2627/512) (iadd (-9208205863/10000000000) (-566539227/625000000) (imul_py (-1827423169/2000000000) (-182714353/200000000) pt156.2 hd14.1 (by norm_num)) (imul_px (-35545009/5000000000) (35545009/5000000000) pt156.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4223479657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-566539227/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (470491753/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (259854441/2500000000) := imul_nn (470491753/5000000000) (259854441/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-2266181803/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-1092660147/5000000000) := imul_px (-2266181803/10000000000) (-1092660147/5000000000) hp14 hs14 (by norm_num)
  have hS14 : (-156485577/1250000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-142008801/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-657040639/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (105680353/2000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp160 rp161 h1 h2
  have hx15r : (19191951775204707577/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2401278889259393/64000000000000) := imul_nn (19191951775204707577/512000000000000000) (2401278889259393/64000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6363127/1048576) (6401033/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (18953/1048576) (by norm_num) hx15
  have hc15r : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2460596843/2500000000) := cos_encl2 _ (12465/2048) (isub (9770114897/10000000000) (2460596843/2500000000) (imul_nn (980545013/1000000000) (9807052139/10000000000) pt159.1 hd15.1 (by norm_num)) (imul_nx (-35335233/10000000000) (35335233/10000000000) pt159.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-222167803/1250000000) := sin_encl2 _ (12465/2048) (iadd (-2132186493/10000000000) (-222167803/1250000000) (imul_py (-195492413/1000000000) (-1954604787/10000000000) pt159.2 hd15.1 (by norm_num)) (imul_px (-177262363/10000000000) (177262363/10000000000) pt159.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2460596843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-222167803/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2269408849/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2335082647/10000000000) := imul_nn (2269408849/10000000000) (2335082647/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-505856099/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-412842291/10000000000) := imul_px (-505856099/10000000000) (-412842291/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (1017524233/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1096536923/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-581448369/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (57779737/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp163 rp164 h1 h2
  have hx16r : (9824668137253336627/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (157344409987158363/4096000000000000) := imul_nn (9824668137253336627/256000000000000000) (157344409987158363/4096000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (177863/262144) (187449/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1427/2048) (4793/262144) (by norm_num) hx16
  have hc16r : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311459181/400000000) := cos_encl2 _ (1427/2048) (isub (3775262333/5000000000) (311459181/400000000) (imul_nn (1916965287/2500000000) (7669143043/10000000000) pt162.1 hd16.1 (by norm_num)) (imul_px (-58668241/5000000000) (58668241/5000000000) pt162.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6557716643/10000000000) := sin_encl2 _ (1427/2048) (iadd (6276201131/10000000000) (6557716643/10000000000) (imul_nn (3208211273/5000000000) (1604373807/2500000000) pt162.2 hd16.1 (by norm_num)) (imul_px (-28044283/2000000000) (28044283/2000000000) pt162.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (311459181/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6557716643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (338774633/2000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1785059357/10000000000) := imul_nn (338774633/2000000000) (1785059357/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (140799337/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (751682029/5000000000) := imul_nn (140799337/1000000000) (751682029/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (1355698699/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3978133203/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (30637079/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (404730883/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp166 rp167 h1 h2
  have hx17r : (5019745742329935253/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (643139429100964197/16384000000000000) := imul_nn (5019745742329935253/128000000000000000) (643139429100964197/16384000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (397739/262144) (407637/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1573/1024) (4949/262144) (by norm_num) hx17
  have hc17r : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (53524169/1000000000) := cos_encl2 _ (1573/1024) (isub (15782801/1000000000) (53524169/1000000000) (imul_nn (346503969/10000000000) (346565731/10000000000) pt165.1 hd17.1 (by norm_num)) (imul_px (-188675959/10000000000) (188675959/10000000000) pt165.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000535599/10000000000) := sin_encl2 _ (1573/1024) (iadd (9985669011/10000000000) (10000535599/10000000000) (imul_nn (2498052951/2500000000) (4996996403/5000000000) pt165.2 hd17.1 (by norm_num)) (imul_px (-6542793/10000000000) (6542793/10000000000) pt165.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (53524169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (10000535599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (34268481/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (118815809/10000000000) := imul_nn (34268481/10000000000) (118815809/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2168143131/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2219972297/10000000000) := imul_nn (2168143131/10000000000) (2219972297/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (2745665879/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (1024237253/2500000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2413239763/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3838895829/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp169 rp170 h1 h2
  have hx18r : (2560508081025431561/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (32805719452131631/819200000000000) := imul_nn (2560508081025431561/64000000000000000) (32805719452131631/819200000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (151311/65536) (153841/65536) hx18r (by norm_num)
  have hd18 := dtrig _ (149/64) (1265/65536) (by norm_num) hx18
  have hc18r : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53826257/80000000) := cos_encl2 _ (149/64) (isub (-7010092399/10000000000) (-53826257/80000000) (imul_py (-1373965431/2000000000) (-6868547369/10000000000) pt168.1 hd18.1 (by norm_num)) (imul_px (-35066311/2500000000) (35066311/2500000000) pt168.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (14798683/20000000) := sin_encl2 _ (149/64) (iadd (7132779907/10000000000) (14798683/20000000) (imul_nn (45408649/62500000) (7266737567/10000000000) pt168.2 hd18.1 (by norm_num)) (imul_nx (-132603933/10000000000) (132603933/10000000000) pt168.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-53826257/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (14798683/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1509595209/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1416555251/10000000000) := imul_px (-1509595209/10000000000) (-1416555251/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (187714647/1250000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (796709219/5000000000) := imul_nn (187714647/1250000000) (796709219/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (123607067/1000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2680393761/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3914956939/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5432314267/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp172 rp173 h1 h2
  have hx19r : (20867239045345891413/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (83548456033873159/2048000000000000) := imul_nn (20867239045345891413/512000000000000000) (83548456033873159/2048000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3205717/1048576) (3246507/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (6301/2048) (20395/1048576) (by norm_num) hx19
  have hc19r : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2491104519/2500000000) := cos_encl2 _ (6301/2048) (isub (-1951474/1953125) (-2491104519/2500000000) (imul_py (-498946313/500000000) (-1247129837/1250000000) pt171.1 hd19.1 (by norm_num)) (imul_px (-631031/500000000) (631031/500000000) pt171.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (33718431/400000000) := sin_encl2 _ (6301/2048) (iadd (454654059/10000000000) (33718431/400000000) (imul_nn (10136657/156250000) (324434393/5000000000) pt171.2 hd19.1 (by norm_num)) (imul_nx (-194091989/10000000000) (194091989/10000000000) pt171.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2491104519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (33718431/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-16725733/80000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-63675673/312500000) := imul_px (-16725733/80000000) (-63675673/312500000) hp19 hc19 (by norm_num)
  have hi19 : (46486051/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (88194157/5000000000) := imul_nn (46486051/5000000000) (88194157/5000000000) hp19 hs19 (by norm_num)
  have hS19 : (-170929191/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (25710889/400000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (4007929041/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5608702581/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp175 rp176 h1 h2
  have hx20r : (21230754622670458263/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (680031226096959349/16384000000000000) := imul_nn (21230754622670458263/512000000000000000) (680031226096959349/16384000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (3950197/1048576) (3991947/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (1939/512) (20875/1048576) (by norm_num) hx20
  have hc20r : (-4053829281/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3933269347/5000000000) := cos_encl2 _ (1939/512) (isub (-4053829281/5000000000) (-3933269347/5000000000) (imul_py (-3993945041/5000000000) (-3993153587/5000000000) pt174.1 hd20.1 (by norm_num)) (imul_nx (-748553/62500000) (748553/62500000) pt174.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-617513523/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2927949/5000000) := sin_encl2 _ (1939/512) (iadd (-617513523/1000000000) (-2927949/5000000) (imul_py (-3008056351/5000000000) (-375932533/625000000) pt174.2 hd20.1 (by norm_num)) (imul_nx (-2484727/156250000) (2484727/156250000) pt174.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4053829281/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3933269347/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-617513523/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2927949/5000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1650910567/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-391189277/2500000000) := imul_px (-1650910567/10000000000) (-391189277/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-628701611/5000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-58240723/500000000) := imul_px (-628701611/5000000000) (-58240723/500000000) hp20 hs20 (by norm_num)
  have hS20 : (-1252778261/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-921984883/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (2750525819/10000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (4443888121/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp178 rp179 h1 h2
  have hx21r : (21576530516139222847/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (4319416208521379/102400000000000) := imul_nn (21576530516139222847/512000000000000000) (4319416208521379/102400000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4657889/1048576) (4700447/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9139/2048) (21279/1048576) (by norm_num) hx21
  have hc21r : (-667633617/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2276776361/10000000000) := cos_encl2 _ (9139/2048) (isub (-667633617/2500000000) (-2276776361/10000000000) (imul_py (-1236955057/5000000000) (-494680143/2000000000) pt177.1 hd21.1 (by norm_num)) (imul_nx (-98312177/5000000000) (98312177/5000000000) pt177.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-243484023/250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818479281/5000000000) := sin_encl2 _ (9139/2048) (iadd (-243484023/250000000) (-4818479281/5000000000) (imul_py (-4844578639/5000000000) (-2421790551/2500000000) pt177.2 hd21.1 (by norm_num)) (imul_nx (-25101821/5000000000) (25101821/5000000000) pt177.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-667633617/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2276776361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-243484023/250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4818479281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-529870227/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-110281131/2500000000) := imul_px (-529870227/10000000000) (-110281131/2500000000) hp21 hc21 (by norm_num)
  have hi21 : (-30194081/156250000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-186715693/1000000000) := imul_px (-30194081/156250000) (-186715693/1000000000) hp21 hs21 (by norm_num)
  have hS21 : (-3035426749/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-1363109407/10000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (163620927/2000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (2576731191/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (314154121/5000000000) (1422856289/10000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (566201909/500000000) (1428022413/400000000) hT hI21 (by norm_num)
  have e3 := icmul (-11127274767/10000000000) (-2315903751/2500000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (165014331/2000000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (2785980161/1000000000) := iadd (165014331/2000000000) (2785980161/1000000000) (iadd (5976173211/5000000000) (18561708307/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-21027889161/5000000000) (-1886788353/1000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-603921373/5000000000) (-75419021/2000000000) hM hI21 (by norm_num)
  have f3 := icmul (-634075701/156250000) (-3921029553/1000000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (-2468387687/10000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (286510051/125000000) := isub (-2468387687/10000000000) (286510051/125000000) (isub (-41678683217/10000000000) (-1103752549/625000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (40666167/2000000000) (248376669/10000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-13386828881/5000000000) (-12922403479/5000000000) hT hi21 (by norm_num)
  have hY := iadd (-26570326927/10000000000) (-25596430289/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-7341341647/10000000000) (-6105956057/10000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (860642647/10000000000) (90582243/1000000000) hM hi21 (by norm_num)
  have hYI := isub (-8247164077/10000000000) (-435412419/625000000) v1 v2 (by norm_num)
  have hm := imul_py (-2526855469/10000000000) (-612182617/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-480532923341/2500000000) (-383680427551/2000000000) hm hsq (by norm_num)
  have hwi := imul_nn (4325561523/5000000000) (2706050873/2500000000) hT h2s (by norm_num)
  have g1 := imul_nx (16925084597/2000000000) (101848035669/10000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-2091692013/10000000000) (-807650217/5000000000) hwi hi21 (by norm_num)
  have hZ := iadd (20633432743/2500000000) (20046547047/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-573542317/10000000000) (-381622253/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (358195784603/10000000000) (37143680027/1000000000) hw hi21 (by norm_num)
  have hZI := isub (-372010342587/10000000000) (-44822175857/1250000000) g3 g4 (by norm_num)
  have hPR2 : (3487700401/2500000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (5192839253/1250000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-230659927/5000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (12810729951/5000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (3487700401/2500000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 21 σ t (17/32) (69/128) (28375/2048) (3328827/16777216) (3487700401/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile5 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp180 rp181 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt120.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt120.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt120.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt120.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-3391742759/5000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3367804837/5000000000) := imul_px (-3391742759/5000000000) (-3367804837/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1225538037/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1155516117/10000000000) := imul_px (-1225538037/10000000000) (-1155516117/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (1608257241/5000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1632195163/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1225538037/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1155516117/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp182 rp183 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt123.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt123.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt123.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt123.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-152776241/312500000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-1202077709/2500000000) := imul_px (-152776241/312500000) (-1202077709/2500000000) hp3 hc3 (by norm_num)
  have hi3 : (512966667/2000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2659309799/10000000000) := imul_nn (512966667/2000000000) (2659309799/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-167232523/1000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-154392051/1000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (669647649/5000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (751896841/5000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp184 rp185 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt126.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt126.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt126.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt126.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (35113049/80000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4467454613/10000000000) := imul_nn (35113049/80000000) (4467454613/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (77852227/500000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (103602643/625000000) := imul_nn (77852227/500000000) (103602643/625000000) hp4 hs4 (by norm_num)
  have hS4 : (543361179/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2923534103/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1448169919/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (316143597/1000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp186 rp187 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt129.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt129.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt129.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt129.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-805812561/2000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3952519039/10000000000) := imul_px (-805812561/2000000000) (-3952519039/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-1271551997/10000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1170702339/10000000000) := imul_px (-1271551997/10000000000) (-1170702339/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-131225691/1000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-128623117/1250000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1624787841/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1990733631/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp188 rp189 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt132.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt132.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt132.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt132.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3549033119/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (725541877/2000000000) := imul_nn (3549033119/10000000000) (725541877/2000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1239566801/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-568859117/5000000000) := imul_px (-1239566801/10000000000) (-568859117/5000000000) hp6 hs6 (by norm_num)
  have hS6 : (2236776209/10000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2598724449/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (4815263/125000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (853015397/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp190 rp191 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt135.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt135.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt135.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt135.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-890513879/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-79083667/1000000000) := imul_px (-890513879/10000000000) (-79083667/1000000000) hp7 hc7 (by norm_num)
  have hi7 : (52137721/156250000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1705004453/5000000000) := imul_nn (52137721/156250000) (1705004453/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (134626233/1000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1807887779/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (232627199/625000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4263024303/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp192 rp193 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt138.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt138.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt138.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt138.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-1423655743/5000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-1378456387/5000000000) := imul_px (-1423655743/5000000000) (-1378456387/5000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1665713363/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-780938717/5000000000) := imul_px (-1665713363/10000000000) (-780938717/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-375262289/2500000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-189804999/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (2056321821/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2701146869/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp194 rp195 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt141.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt141.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt141.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt141.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (404670939/2500000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (860777007/5000000000) := imul_nn (404670939/2500000000) (860777007/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2578426309/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2485870747/10000000000) := imul_px (-2578426309/10000000000) (-2485870747/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (588173/50000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (772529019/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-65263061/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (107638061/5000000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp196 rp197 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt144.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt144.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt144.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt144.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (501900831/2000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2595258989/10000000000) := imul_nn (501900831/2000000000) (2595258989/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1250026543/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (337797953/2500000000) := imul_nn (1250026543/10000000000) (337797953/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (525427751/2000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (420973501/1250000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (145584411/2000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (783233967/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp198 rp199 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt147.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt147.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt147.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt147.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-160556201/2500000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-546840699/10000000000) := imul_px (-160556201/2500000000) (-546840699/10000000000) hp11 hc11 (by norm_num)
  have hi11 : (52396453/200000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (672180937/2500000000) := imul_nn (52396453/200000000) (672180937/2500000000) hp11 hs11 (by norm_num)
  have hS11 : (1984913951/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (2820947309/10000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (669548941/2000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2127595841/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp200 rp201 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt150.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt150.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt150.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt150.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2598283033/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2535724479/10000000000) := imul_px (-2598283033/10000000000) (-2535724479/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (165323753/5000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (422463513/10000000000) := imul_nn (165323753/5000000000) (422463513/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-306684541/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (28522283/1000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3678392211/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (935531039/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp202 rp203 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (18177796096323265113/512000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (540201/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4203/1024) (2217/131072) (by norm_num) hx13
  have hc13r : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348235267/625000000) := cos_encl2 _ (4203/1024) (isub (-1170052963/2000000000) (-348235267/625000000) (imul_py (-713927881/1250000000) (-5710606039/10000000000) pt153.1 hd13.1 (by norm_num)) (imul_nx (-138841767/10000000000) (138841767/10000000000) pt153.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8110731309/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8305115741/10000000000) (-8110731309/10000000000) (imul_py (-8208510631/10000000000) (-8207336419/10000000000) pt153.2 hd13.1 (by norm_num)) (imul_nx (-9660511/1000000000) (9660511/1000000000) pt153.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-348235267/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8110731309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1467880437/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-274053081/2000000000) := imul_px (-1467880437/10000000000) (-274053081/2000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2083823093/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-997337107/5000000000) := imul_px (-2083823093/10000000000) (-997337107/5000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2081249519/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-43401703/400000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (797284559/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2682980981/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp204 rp205 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (74883251727858313/2048000000000000) := imul_nn (233787491187208573/6400000000000000) (74883251727858313/2048000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670219/131072) (674805/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (2293/131072) (by norm_num) hx14
  have hc14r : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4223479657/10000000000) := cos_encl2 _ (2627/512) (isub (487895591/1250000000) (4223479657/10000000000) (imul_nn (1015752819/2500000000) (4063633109/10000000000) pt156.1 hd14.1 (by norm_num)) (imul_nx (-39961637/2500000000) (39961637/2500000000) pt156.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-566539227/625000000) := sin_encl2 _ (2627/512) (iadd (-9208205863/10000000000) (-566539227/625000000) (imul_py (-1827423169/2000000000) (-182714353/200000000) pt156.2 hd14.1 (by norm_num)) (imul_px (-35545009/5000000000) (35545009/5000000000) pt156.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4223479657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-566539227/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (230445269/2500000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (1018206991/10000000000) := imul_nn (230445269/2500000000) (1018206991/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1109968597/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-85628999/400000000) := imul_px (-1109968597/5000000000) (-85628999/400000000) hp14 hs14 (by norm_num)
  have hS14 : (-1159468443/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-522153/78125000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-156342019/2500000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (271128003/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp206 rp207 h1 h2
  have hx15r : (19191951775204707577/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2401278889259393/64000000000000) := imul_nn (19191951775204707577/512000000000000000) (2401278889259393/64000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6363127/1048576) (6401033/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (18953/1048576) (by norm_num) hx15
  have hc15r : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2460596843/2500000000) := cos_encl2 _ (12465/2048) (isub (9770114897/10000000000) (2460596843/2500000000) (imul_nn (980545013/1000000000) (9807052139/10000000000) pt159.1 hd15.1 (by norm_num)) (imul_nx (-35335233/10000000000) (35335233/10000000000) pt159.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-222167803/1250000000) := sin_encl2 _ (12465/2048) (iadd (-2132186493/10000000000) (-222167803/1250000000) (imul_py (-195492413/1000000000) (-1954604787/10000000000) pt159.2 hd15.1 (by norm_num)) (imul_px (-177262363/10000000000) (177262363/10000000000) pt159.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2460596843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-222167803/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2221900043/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2286199283/10000000000) := imul_nn (2221900043/10000000000) (2286199283/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-495266347/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-404199669/10000000000) := imul_px (-495266347/10000000000) (-404199669/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (2656079/25000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2219363699/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1120634423/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (138056337/10000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp208 rp209 h1 h2
  have hx16r : (9824668137253336627/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (157344409987158363/4096000000000000) := imul_nn (9824668137253336627/256000000000000000) (157344409987158363/4096000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (177863/262144) (187449/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1427/2048) (4793/262144) (by norm_num) hx16
  have hc16r : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311459181/400000000) := cos_encl2 _ (1427/2048) (isub (3775262333/5000000000) (311459181/400000000) (imul_nn (1916965287/2500000000) (7669143043/10000000000) pt162.1 hd16.1 (by norm_num)) (imul_px (-58668241/5000000000) (58668241/5000000000) pt162.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6557716643/10000000000) := sin_encl2 _ (1427/2048) (iadd (6276201131/10000000000) (6557716643/10000000000) (imul_nn (3208211273/5000000000) (1604373807/2500000000) pt162.2 hd16.1 (by norm_num)) (imul_px (-28044283/2000000000) (28044283/2000000000) pt162.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (311459181/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6557716643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (51799279/312500000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1746809239/10000000000) := imul_nn (51799279/312500000) (1746809239/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (172227869/1250000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (735575043/5000000000) := imul_nn (172227869/1250000000) (735575043/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (170000533/625000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (1983086469/5000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (257188529/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1609206423/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp210 rp211 h1 h2
  have hx17r : (5019745742329935253/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (643139429100964197/16384000000000000) := imul_nn (5019745742329935253/128000000000000000) (643139429100964197/16384000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (397739/262144) (407637/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1573/1024) (4949/262144) (by norm_num) hx17
  have hc17r : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (53524169/1000000000) := cos_encl2 _ (1573/1024) (isub (15782801/1000000000) (53524169/1000000000) (imul_nn (346503969/10000000000) (346565731/10000000000) pt165.1 hd17.1 (by norm_num)) (imul_px (-188675959/10000000000) (188675959/10000000000) pt165.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000535599/10000000000) := sin_encl2 _ (1573/1024) (iadd (9985669011/10000000000) (10000535599/10000000000) (imul_nn (2498052951/2500000000) (4996996403/5000000000) pt165.2 hd17.1 (by norm_num)) (imul_px (-6542793/10000000000) (6542793/10000000000) pt165.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (53524169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (10000535599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (33518307/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (58107383/5000000000) := imul_nn (33518307/10000000000) (58107383/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (53017003/250000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2171374027/10000000000) := imul_nn (53017003/250000000) (2171374027/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (550705367/2000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (510298463/1250000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2377868649/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (75611609/200000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp212 rp213 h1 h2
  have hx18r : (2560508081025431561/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (32805719452131631/819200000000000) := imul_nn (2560508081025431561/64000000000000000) (32805719452131631/819200000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (151311/65536) (153841/65536) hx18r (by norm_num)
  have hd18 := dtrig _ (149/64) (1265/65536) (by norm_num) hx18
  have hc18r : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53826257/80000000) := cos_encl2 _ (149/64) (isub (-7010092399/10000000000) (-53826257/80000000) (imul_py (-1373965431/2000000000) (-6868547369/10000000000) pt168.1 hd18.1 (by norm_num)) (imul_px (-35066311/2500000000) (35066311/2500000000) pt168.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (14798683/20000000) := sin_encl2 _ (149/64) (iadd (7132779907/10000000000) (14798683/20000000) (imul_nn (45408649/62500000) (7266737567/10000000000) pt168.2 hd18.1 (by norm_num)) (imul_nx (-132603933/10000000000) (132603933/10000000000) pt168.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-53826257/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (14798683/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1475888953/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-346231669/2500000000) := imul_px (-1475888953/10000000000) (-346231669/2500000000) hp18 hc18 (by norm_num)
  have hi18 : (734093561/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (24341259/156250000) := imul_nn (734093561/5000000000) (24341259/156250000) hp18 hs18 (by norm_num)
  have hS18 : (638818941/5000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (674365257/2500000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3846055771/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2669210513/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp214 rp215 h1 h2
  have hx19r : (20867239045345891413/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (83548456033873159/2048000000000000) := imul_nn (20867239045345891413/512000000000000000) (83548456033873159/2048000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3205717/1048576) (3246507/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (6301/2048) (20395/1048576) (by norm_num) hx19
  have hc19r : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2491104519/2500000000) := cos_encl2 _ (6301/2048) (isub (-1951474/1953125) (-2491104519/2500000000) (imul_py (-498946313/500000000) (-1247129837/1250000000) pt171.1 hd19.1 (by norm_num)) (imul_px (-631031/500000000) (631031/500000000) pt171.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (33718431/400000000) := sin_encl2 _ (6301/2048) (iadd (454654059/10000000000) (33718431/400000000) (imul_nn (10136657/156250000) (324434393/5000000000) pt171.2 hd19.1 (by norm_num)) (imul_nx (-194091989/10000000000) (194091989/10000000000) pt171.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2491104519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (33718431/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-2043172077/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-995642027/5000000000) := imul_px (-2043172077/10000000000) (-995642027/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (90857827/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (34475421/2000000000) := imul_nn (90857827/10000000000) (34475421/2000000000) hp19 hs19 (by norm_num)
  have hS19 : (-153106839/2000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (353088487/5000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1968456799/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5510798131/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp216 rp217 h1 h2
  have hx20r : (21230754622670458263/512000000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (680031226096959349/16384000000000000) := imul_nn (21230754622670458263/512000000000000000) (680031226096959349/16384000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (3950197/1048576) (3991947/1048576) hx20r (by norm_num)
  have hd20 := dtrig _ (1939/512) (20875/1048576) (by norm_num) hx20
  have hc20r : (-4053829281/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3933269347/5000000000) := cos_encl2 _ (1939/512) (isub (-4053829281/5000000000) (-3933269347/5000000000) (imul_py (-3993945041/5000000000) (-3993153587/5000000000) pt174.1 hd20.1 (by norm_num)) (imul_nx (-748553/62500000) (748553/62500000) pt174.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-617513523/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2927949/5000000) := sin_encl2 _ (1939/512) (iadd (-617513523/1000000000) (-2927949/5000000) (imul_py (-3008056351/5000000000) (-375932533/625000000) pt174.2 hd20.1 (by norm_num)) (imul_nx (-2484727/156250000) (2484727/156250000) pt174.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-4053829281/5000000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-3933269347/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-617513523/1000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-2927949/5000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-1612721411/10000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-95535021/625000000) := imul_px (-1612721411/10000000000) (-95535021/625000000) hp20 hc20 (by norm_num)
  have hi20 : (-307079187/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-142233671/1250000000) := imul_px (-307079187/2500000000) (-142233671/1250000000) hp20 hs20 (by norm_num)
  have hS20 : (-1189127803/5000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-411191681/5000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (54171937/200000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (4372928763/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp218 rp219 h1 h2
  have hx21r : (21576530516139222847/512000000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (4319416208521379/102400000000000) := imul_nn (21576530516139222847/512000000000000000) (4319416208521379/102400000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4657889/1048576) (4700447/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (9139/2048) (21279/1048576) (by norm_num) hx21
  have hc21r : (-667633617/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2276776361/10000000000) := cos_encl2 _ (9139/2048) (isub (-667633617/2500000000) (-2276776361/10000000000) (imul_py (-1236955057/5000000000) (-494680143/2000000000) pt177.1 hd21.1 (by norm_num)) (imul_nx (-98312177/5000000000) (98312177/5000000000) pt177.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-243484023/250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4818479281/5000000000) := sin_encl2 _ (9139/2048) (iadd (-243484023/250000000) (-4818479281/5000000000) (imul_py (-4844578639/5000000000) (-2421790551/2500000000) pt177.2 hd21.1 (by norm_num)) (imul_nx (-25101821/5000000000) (25101821/5000000000) pt177.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-667633617/2500000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-2276776361/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-243484023/250000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-4818479281/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-517415799/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-53844501/1250000000) := imul_px (-517415799/10000000000) (-53844501/1250000000) hp21 hc21 (by norm_num)
  have hi21 : (-7548001/40000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-18232699/100000000) := imul_px (-7548001/40000000) (-18232699/100000000) hp21 hs21 (by norm_num)
  have hS21 : (-579134281/2000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-125313937/1000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (4107983/50000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (2549658863/10000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have e1 := imul_nx (567828777/10000000000) (1334723539/10000000000) hM hS21 (by norm_num)
  have e2 := imul_nn (45489493/40000000) (35325473749/10000000000) hT hI21 (by norm_num)
  have e3 := icmul (-10865731779/10000000000) (-1130734521/1250000000) (((21:ℕ)):ℝ) (by positivity) hr21 (by norm_num)
  have hPR : (134308781/1250000000) ≤ PRe 21 σ t ∧ PRe 21 σ t ≤ (172589507/62500000) := iadd (134308781/1250000000) (172589507/62500000) (iadd (11940202027/10000000000) (4582524661/1250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-40119470761/10000000000) (-3469140123/2000000000) hT hS21 (by norm_num)
  have f2 := imul_py (-1175233383/10000000000) (-372285959/10000000000) hM hI21 (by norm_num)
  have f3 := icmul (-158508021/40000000) (-382886679/100000000) (((21:ℕ)):ℝ) (by positivity) hi21 (by norm_num)
  have hPI : (-729258451/5000000000) ≤ PIm 21 σ t ∧ PIm 21 σ t ≤ (11728269009/5000000000) := isub (-729258451/5000000000) (11728269009/5000000000) (isub (-19873592401/5000000000) (-505327101/312500000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (48796579/2500000000) (47699269/2000000000) hM hr21 (by norm_num)
  have u2 := imul_px (-26144351609/10000000000) (-6309332901/2500000000) hT hi21 (by norm_num)
  have hY := iadd (-25949165293/10000000000) (-24998835259/10000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-716878579/1000000000) (-1192487433/2000000000) hT hr21 (by norm_num)
  have v2 := imul_nx (826169173/10000000000) (434894589/5000000000) hM hi21 (by norm_num)
  have hYI := isub (-1004821871/1250000000) (-3394303169/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-1260375977/5000000000) (-2442626953/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1922125589849/10000000000) (-5994987607/31250000) hm hsq (by norm_num)
  have hwi := imul_nn (168967247/156250000) (1298904419/1000000000) hT h2s (by norm_num)
  have g1 := imul_nx (82636061747/10000000000) (49726907393/5000000000) hw hr21 (by norm_num)
  have g2 := imul_px (-612758241/2500000000) (-1971666531/10000000000) hwi hi21 (by norm_num)
  have hZ := iadd (80185028783/10000000000) (19496429651/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-168018417/2500000000) (-465815403/10000000000) hwi hr21 (by norm_num)
  have g4 := imul_nx (6995507491/200000000) (181352573429/5000000000) hw hi21 (by norm_num)
  have hZI := isub (-181688610263/5000000000) (-350241189953/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2778416487/2000000000) ≤ PRe2 21 σ t ∧ PRe2 21 σ t ≤ (40975737689/10000000000) := PRe2_encl 21 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (493813169/10000000000) ≤ PIm2 21 σ t ∧ PIm2 21 σ t ≤ (26085979511/10000000000) := PIm2_encl 21 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2778416487/2000000000)^2 ≤ PRe2 21 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (493813169/10000000000)^2 ≤ PIm2 21 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 21 σ t (69/128) (35/64) (28375/2048) (406323/2097152) (2778416487/2000000000) (493813169/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp21.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile6 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (69/128)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-59/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11546379/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_mid 2 (by norm_num) rp121 rp122 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (78672204993448089/8192000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3481187/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6809/2048) (5021/1048576) (by norm_num) hx2
  have hc2r : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-982398151/1000000000) := cos_encl2 _ (6809/2048) (isub (-1968306579/2000000000) (-982398151/1000000000) (imul_py (-9832813567/10000000000) (-4916350419/5000000000) pt220.1 hd2.1 (by norm_num)) (imul_nx (-272479/312500000) (272479/312500000) pt220.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1773823301/10000000000) := sin_encl2 _ (6809/2048) (iadd (-467002761/2500000000) (-1773823301/10000000000) (imul_py (-1820927611/10000000000) (-910453367/5000000000) pt220.2 hd2.1 (by norm_num)) (imul_nx (-47083433/10000000000) (47083433/10000000000) pt220.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-982398151/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1773823301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-851237347/1250000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3380519563/5000000000) := imul_px (-851237347/1250000000) (-3380519563/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-5170319/40000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-1220776803/10000000000) := imul_px (-5170319/40000000) (-1220776803/10000000000) hp2 hs2 (by norm_num)
  have hS2 : (398762653/1250000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1619480437/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-5170319/40000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-1220776803/10000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (2319859/4194304) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_mid 3 (by norm_num) rp124 rp125 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (124692494763724703/8192000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783813/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1363/512) (7611/1048576) (by norm_num) hx3
  have hc3r : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4419307929/5000000000) := cos_encl2 _ (1363/512) (isub (-1781163747/2000000000) (-4419307929/5000000000) (imul_py (-2218083539/2500000000) (-8872100437/10000000000) pt221.1 hd3.1 (by norm_num)) (imul_px (-33484579/10000000000) (33484579/10000000000) pt221.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4677606933/10000000000) := sin_encl2 _ (1363/512) (iadd (4548687237/10000000000) (4677606933/10000000000) (imul_nn (4613086323/10000000000) (4613207847/10000000000) pt221.2 hd3.1 (by norm_num)) (imul_nx (-32199543/5000000000) (32199543/5000000000) pt221.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4419307929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4677606933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-993649699/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-977723243/2000000000) := imul_px (-993649699/2000000000) (-977723243/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2515867477/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (1304737627/5000000000) := imul_nn (2515867477/10000000000) (1304737627/5000000000) hp3 hs3 (by norm_num)
  have hS3 : (-1778147271/10000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1649655341/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1223287727/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1388698451/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7946425/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (8032961/16777216) := rpow_mid 4 (by norm_num) rp127 rp128 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (157344409987001733/8192000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (197067/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (751/2048) (4811/524288) (by norm_num) hx4
  have hc4r : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368058961/10000000000) := cos_encl2 _ (751/2048) (isub (930186557/1000000000) (9368058961/10000000000) (imul_nn (9334765751/10000000000) (466757939/500000000) pt222.1 hd4.1 (by norm_num)) (imul_px (-32900181/10000000000) (32900181/10000000000) pt222.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835511191/5000000000) := sin_encl2 _ (751/2048) (iadd (437443481/1250000000) (1835511191/5000000000) (imul_nn (3585209639/10000000000) (3585360591/10000000000) pt222.2 hd4.1 (by norm_num)) (imul_px (-85661791/10000000000) (85661791/10000000000) pt222.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9368058961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1835511191/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4405771321/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (4485443371/10000000000) := imul_nn (4405771321/10000000000) (4485443371/10000000000) hp4 hc4 (by norm_num)
  have hi4 : (828769639/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1757692077/10000000000) := imul_nn (828769639/5000000000) (1757692077/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (52552481/200000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (283578803/1000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (576165401/2000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3072647/9765625) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (7045815/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (7134971/16777216) := rpow_mid 5 (by norm_num) rp130 rp131 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (365342406122328909/16384000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3639345/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3543/1024) (11313/1048576) (by norm_num) hx5
  have hc5r : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463150443/10000000000) := cos_encl2 _ (3543/1024) (isub (-9531245551/10000000000) (-9463150443/10000000000) (imul_py (-1187184297/1250000000) (-4748460809/5000000000) pt223.1 hd5.1 (by norm_num)) (imul_nx (-1350847/400000000) (1350847/400000000) pt223.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378440369/1250000000) := sin_encl2 _ (3543/1024) (iadd (-3232640067/10000000000) (-378440369/1250000000) (imul_py (-3130172599/10000000000) (-156499521/500000000) pt223.2 hd5.1 (by norm_num)) (imul_nx (-25616867/2500000000) (25616867/2500000000) pt223.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9463150443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-378440369/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-4053423441/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-397417589/1000000000) := imul_px (-4053423441/10000000000) (-397417589/1000000000) hp5 hc5 (by norm_num)
  have hi5 : (-687384401/5000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-127144853/1000000000) := imul_px (-687384401/5000000000) (-127144853/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-1425799391/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-56919393/500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1506058203/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (937470999/5000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3193137/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (404769/1048576) := rpow_mid 6 (by norm_num) rp133 rp134 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (406729399514556467/16384000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (783125/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12261/2048) (1579/131072) (by norm_num) hx6
  have hc6r : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799607581/5000000000) := cos_encl2 _ (12261/2048) (isub (9528155883/10000000000) (4799607581/5000000000) (imul_nn (382533541/400000000) (239100813/250000000) pt224.1 hd6.1 (by norm_num)) (imul_nx (-17591321/5000000000) (17591321/5000000000) pt224.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561013081/2000000000) := sin_encl2 _ (12261/2048) (iadd (-23716481/78125000) (-561013081/2000000000) (imul_py (-2920493447/10000000000) (-1460140763/5000000000) pt224.2 hd6.1 (by norm_num)) (imul_px (-115216121/10000000000) (115216121/10000000000) pt224.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799607581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-561013081/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3626907717/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3705467913/10000000000) := imul_nn (3626907717/10000000000) (3705467913/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1171837927/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-213550523/2000000000) := imul_px (-1171837927/10000000000) (-213550523/2000000000) hp6 hs6 (by norm_num)
  have hS6 : (1100554163/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2567080053/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (83555069/2500000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (807189383/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (5877045/16777216) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2983539/8388608) := rpow_mid 7 (by norm_num) rp136 rp137 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (441721603835344033/16384000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (958295/524288) (971945/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1885/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127092999/500000000) := cos_encl2 _ (1885/1024) (isub (-1396502533/5000000000) (-127092999/500000000) (imul_py (-1333772767/5000000000) (-333414939/1250000000) pt225.1 hd7.1 (by norm_num)) (imul_px (-31364883/2500000000) (31364883/2500000000) pt225.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (967237017/1000000000) := sin_encl2 _ (1885/1024) (iadd (4801051601/5000000000) (967237017/1000000000) (imul_nn (2409207097/2500000000) (1204705623/1250000000) pt225.2 hd7.1 (by norm_num)) (imul_nx (-17362593/5000000000) (17362593/5000000000) pt225.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-127092999/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (967237017/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-248343931/2500000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-178082293/2000000000) := imul_px (-248343931/2500000000) (-178082293/2000000000) hp7 hc7 (by norm_num)
  have hi7 : (3363608873/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3440128997/10000000000) := imul_nn (3363608873/10000000000) (3440128997/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (603866301/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (419167147/2500000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3697829149/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (212365919/500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (683609/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (347403/1048576) := rpow_mid 8 (by norm_num) rp139 rp140 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (472033229961110527/16384000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1928075/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (945/256) (7285/524288) (by norm_num) hx8
  have hc8r : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4226395401/5000000000) := cos_encl2 _ (945/256) (isub (-8598824871/10000000000) (-4226395401/5000000000) (imul_py (-8526219381/10000000000) (-2131349073/2500000000) pt226.1 hd8.1 (by norm_num)) (imul_nx (-7260549/1000000000) (7260549/1000000000) pt226.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106306519/10000000000) := sin_encl2 _ (945/256) (iadd (-2671877589/5000000000) (-5106306519/10000000000) (imul_py (-5225283063/10000000000) (-2612389317/5000000000) pt226.2 hd8.1 (by norm_num)) (imul_nx (-23694423/2000000000) (23694423/2000000000) pt226.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4226395401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5106306519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2848870809/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2755357679/10000000000) := imul_px (-2848870809/10000000000) (-2755357679/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-1770435887/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-832251809/5000000000) := imul_px (-1770435887/10000000000) (-832251809/5000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1641138207/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-1078689091/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (963696631/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (1291407381/5000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (2566217/8388608) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5221301/16777216) := rpow_mid 9 (by norm_num) rp142 rp143 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (124692494763777367/4096000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2783813/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1363/256) (7611/524288) (by norm_num) hx9
  have hc9r : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862497221/10000000000) := cos_encl2 _ (1363/256) (isub (140605573/250000000) (5862497221/10000000000) (imul_nn (5743057467/10000000000) (2871831337/5000000000) pt227.1 hd9.1 (by norm_num)) (imul_nx (-118834547/10000000000) (118834547/10000000000) pt227.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101741979/10000000000) := sin_encl2 _ (1363/256) (iadd (-8269364087/10000000000) (-8101741979/10000000000) (imul_py (-8185984309/10000000000) (-8185121757/10000000000) pt227.2 hd9.1 (by norm_num)) (imul_px (-41689889/5000000000) (41689889/5000000000) pt227.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862497221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101741979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (172054487/1000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (456122497/2500000000) := imul_nn (172054487/1000000000) (456122497/2500000000) hp9 hc9 (by norm_num)
  have hi9 : (-51470803/200000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-1239229917/5000000000) := imul_px (-51470803/200000000) (-1239229917/5000000000) hp9 hs9 (by norm_num)
  have hS9 : (79406663/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (745800897/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-80768361/1250000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (6522183/625000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (151533/524288) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4937079/16777216) := rpow_mid 10 (by norm_num) rp145 rp146 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (52268681610943597/1638400000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (31865/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1027/2048) (999/65536) (by norm_num) hx10
  have hc10r : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8842070629/10000000000) := cos_encl2 _ (1027/2048) (isub (869449733/1000000000) (8842070629/10000000000) (imul_nn (2191943647/2500000000) (8768793371/10000000000) pt228.1 hd10.1 (by norm_num)) (imul_px (-36638629/5000000000) (36638629/5000000000) pt228.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (247038641/500000000) := sin_encl2 _ (1027/2048) (iadd (233643979/500000000) (247038641/500000000) (imul_nn (1201636737/2500000000) (1201776363/2500000000) pt228.2 hd10.1 (by norm_num)) (imul_px (-16708421/1250000000) (16708421/1250000000) pt228.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8842070629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (247038641/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2512938049/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (650495309/2500000000) := imul_nn (2512938049/10000000000) (650495309/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (135058491/1000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (5815741/40000000) := imul_nn (135058491/1000000000) (5815741/40000000) hp10 hs10 (by norm_num)
  have hS10 : (324043089/1250000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3347782133/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (352219011/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (779145089/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1151553/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4693321/16777216) := rpow_mid 11 (by norm_num) rp148 rp149 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (272161113462508759/8192000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (240995/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3733/2048) (2083/131072) (by norm_num) hx11
  have hc11r : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338784677/10000000000) := cos_encl2 _ (3733/2048) (isub (-2646904651/10000000000) (-2338784677/10000000000) (imul_py (-2493002071/10000000000) (-2492687257/10000000000) pt229.1 hd11.1 (by norm_num)) (imul_px (-7695129/500000000) (7695129/500000000) pt229.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430970347/2500000000) := sin_encl2 _ (3733/2048) (iadd (602713797/625000000) (2430970347/2500000000) (imul_nn (9683039613/10000000000) (9684262527/10000000000) pt229.2 hd11.1 (by norm_num)) (imul_nx (-39618861/10000000000) (39618861/10000000000) pt229.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338784677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2430970347/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-740454983/10000000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-128423429/2000000000) := imul_px (-740454983/10000000000) (-128423429/2000000000) hp11 hc11 (by norm_num)
  have hi11 : (1323808443/5000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (136009743/500000000) := imul_nn (1323808443/5000000000) (136009743/500000000) hp11 hs11 (by norm_num)
  have hS11 : (1851889729/10000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (676416247/2500000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (838013727/2500000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2139242519/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (1098787/4194304) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4481311/16777216) := rpow_mid 12 (by norm_num) rp151 rp152 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (564073809501663301/16384000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3158733/1048576) (3193139/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6203/2048) (17203/1048576) (by norm_num) hx12
  have hc12r : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479166177/2500000000) := cos_encl2 _ (6203/2048) (isub (-9954930387/10000000000) (-2479166177/2500000000) (imul_py (-993646617/1000000000) (-397405157/400000000) pt230.1 hd12.1 (by norm_num)) (imul_px (-18464217/10000000000) (18464217/10000000000) pt230.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (161058663/1250000000) := sin_encl2 _ (6203/2048) (iadd (481140667/5000000000) (161058663/1250000000) (imul_nn (1125299587/10000000000) (1125451051/10000000000) pt230.2 hd12.1 (by norm_num)) (imul_nx (-163018253/10000000000) (163018253/10000000000) pt230.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2479166177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (161058663/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-332378887/1250000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-2597880903/10000000000) := imul_px (-332378887/1250000000) (-2597880903/10000000000) hp12 hc12 (by norm_num)
  have hi12 : (252090029/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (344159107/10000000000) := imul_nn (252090029/10000000000) (344159107/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-807141367/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (21556817/2000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3604144937/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (924528829/2000000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4209539/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4294749/16777216) := rpow_mid 13 (by norm_num) rp154 rp155 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (582243504143555973/16384000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4321337/1048576) (4357063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8475/2048) (17863/1048576) (by norm_num) hx13
  have hc13r : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5287855653/10000000000) := cos_encl2 _ (8475/2048) (isub (-2787355951/5000000000) (-5287855653/10000000000) (imul_py (-5431677857/10000000000) (-2715444849/5000000000) pt231.1 hd13.1 (by norm_num)) (imul_nx (-28606809/2000000000) (28606809/2000000000) pt231.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8302492167/10000000000) := sin_encl2 _ (8475/2048) (iadd (-4244386511/5000000000) (-8302492167/10000000000) (imul_py (-8396241759/10000000000) (-839502343/1000000000) pt231.2 hd13.1 (by norm_num)) (imul_nx (-92531263/10000000000) (92531263/10000000000) pt231.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5287855653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8302492167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-89190857/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-331691423/2500000000) := imul_px (-89190857/625000000) (-331691423/2500000000) hp13 hc13 (by norm_num)
  have hi13 : (-2173015443/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2083162341/10000000000) := imul_px (-2173015443/10000000000) (-2083162341/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-2234195079/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-1218981607/10000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (715564747/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (634870451/2500000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (252793/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (2064475/8388608) := rpow_mid 14 (by norm_num) rp157 rp158 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (7488325172780633/204800000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (674771/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10579/2048) (2285/131072) (by norm_num) hx14
  have hc14r : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4534630871/10000000000) := cos_encl2 _ (10579/2048) (isub (4220490227/10000000000) (4534630871/10000000000) (imul_nn (4377227921/10000000000) (4377893177/10000000000) pt232.1 hd14.1 (by norm_num)) (imul_nx (-78368847/5000000000) (78368847/5000000000) pt232.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114136143/1250000000) := sin_encl2 _ (10579/2048) (iadd (-1813419289/2000000000) (-1114136143/1250000000) (imul_py (-280961747/312500000) (-1797881937/2000000000) pt232.2 hd14.1 (by norm_num)) (imul_px (-76320541/10000000000) (76320541/10000000000) pt232.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4534630871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1114136143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (127185629/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (278998377/2500000000) := imul_nn (127185629/1250000000) (278998377/2500000000) hp14 hc14 (by norm_num)
  have hi14 : (-2231454127/10000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2148787063/10000000000) := imul_px (-2231454127/10000000000) (-2148787063/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1216710047/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-102988099/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-800324633/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (390694741/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3897023/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1990177/8388608) := rpow_mid 15 (by norm_num) rp160 rp161 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (614727395649988517/16384000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6400563/1048576) (6438349/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6269/1024) (18893/1048576) (by norm_num) hx15
  have hc15r : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309356069/312500000) := cos_encl2 _ (6269/1024) (isub (9839984229/10000000000) (309356069/312500000) (imul_nn (9868888129/10000000000) (2467622577/2500000000) pt233.1 hd15.1 (by norm_num)) (imul_nx (-289039/100000000) (289039/100000000) pt233.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356521/2500000) := sin_encl2 _ (6269/1024) (iadd (-1782032819/10000000000) (-356521/2500000) (imul_py (-802094303/5000000000) (-1603928213/10000000000) pt233.2 hd15.1 (by norm_num)) (imul_px (-177844213/10000000000) (177844213/10000000000) pt233.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (309356069/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-356521/2500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (457127629/2000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1174303691/5000000000) := imul_nn (457127629/2000000000) (1174303691/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-84556597/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-331251749/10000000000) := imul_px (-84556597/2000000000) (-331251749/10000000000) hp15 hs15 (by norm_num)
  have hS15 : (534464049/5000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (2245619283/10000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-611553809/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (3715187/625000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3763775/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (961549/4194304) := rpow_mid 16 (by norm_num) rp163 rp164 h1 h2
  have hx16r : (314688819974108567/8192000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9843383111134959969/256000000000000000) := imul_nn (314688819974108567/8192000000000000) (9843383111134959969/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (187445/262144) (197067/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (751/1024) (4811/262144) (by norm_num) hx16
  have hc16r : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1887972313/2500000000) := cos_encl2 _ (751/1024) (isub (3652467709/5000000000) (1887972313/2500000000) (imul_nn (3713893391/5000000000) (116078717/156250000) pt234.1 hd16.1 (by norm_num)) (imul_px (-30712841/2500000000) (30712841/2500000000) pt234.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6830323561/10000000000) := sin_encl2 _ (751/1024) (iadd (1280569/1953125) (6830323561/10000000000) (imul_nn (3346427381/5000000000) (6693982079/10000000000) pt234.2 hd16.1 (by norm_num)) (imul_px (-68170741/5000000000) (68170741/5000000000) pt234.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1887972313/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6830323561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (25605907/156250000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (432819817/2500000000) := imul_nn (25605907/156250000) (432819817/2500000000) hp16 hc16 (by norm_num)
  have hi16 : (147087817/1000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1565859507/10000000000) := imul_nn (147087817/1000000000) (1565859507/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (1353853073/5000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (3976898551/10000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (30971319/1250000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1625302499/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3642761/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (465537/2097152) := rpow_mid 17 (by norm_num) rp166 rp167 h1 h2
  have hx17r : (160784857275136913/4096000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40234462698955033311/1024000000000000000) := imul_nn (160784857275136913/4096000000000000) (40234462698955033311/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1630535/1048576) (1669817/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3223/2048) (19641/1048576) (by norm_num) hx17
  have hc17r : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (78987069/5000000000) := cos_encl2 _ (3223/2048) (isub (-43330349/2000000000) (78987069/5000000000) (imul_py (-14670689/5000000000) (-29336229/10000000000) pt235.1 hd17.1 (by norm_num)) (imul_px (-187310367/10000000000) (187310367/10000000000) pt235.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1250063319/1250000000) := sin_encl2 _ (3223/2048) (iadd (999765309/1000000000) (1250063319/1250000000) (imul_nn (9998202687/10000000000) (1999991391/2000000000) pt235.2 hd17.1 (by norm_num)) (imul_nx (-549597/10000000000) (549597/10000000000) pt235.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (78987069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1250063319/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-6011689/1250000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (35067943/10000000000) := imul_px (-6011689/1250000000) (35067943/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (108537259/500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2219965849/10000000000) := imul_nn (108537259/500000000) (2219965849/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (1329806317/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2005983247/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (604628933/2500000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (961317087/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (441529/2097152) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1806453/8388608) := rpow_mid 18 (by norm_num) rp169 rp170 h1 h2
  have hx18r : (82014298630276981/2048000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2052308466694807453/51200000000000000) := imul_nn (82014298630276981/2048000000000000) (2052308466694807453/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (615233/262144) (625343/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2423/1024) (5055/262144) (by norm_num) hx18
  have hc18r : (-3638259891/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3502615113/5000000000) := cos_encl2 _ (2423/1024) (isub (-3638259891/5000000000) (-3502615113/5000000000) (imul_py (-1785384723/2500000000) (-1785052779/2500000000) pt236.1 hd18.1 (by norm_num)) (imul_px (-13498089/1000000000) (13498089/1000000000) pt236.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1372174693/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7137599703/10000000000) := sin_encl2 _ (2423/1024) (iadd (1372174693/2000000000) (7137599703/10000000000) (imul_nn (874823233/1250000000) (874985913/1250000000) pt236.2 hd18.1 (by norm_num)) (imul_nx (-137712399/10000000000) (137712399/10000000000) pt236.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-3638259891/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3502615113/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1372174693/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7137599703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-62678771/400000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1474863193/10000000000) := imul_px (-62678771/400000000) (-1474863193/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1444470691/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (768526697/5000000000) := imul_nn (1444470691/10000000000) (768526697/5000000000) hp18 hs18 (by norm_num)
  have hS18 : (1092643359/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2537103301/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3862986423/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (2691160871/5000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3430769/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (219413/1048576) := rpow_mid 19 (by norm_num) rp172 rp173 h1 h2
  have hx19r : (668387648270568273/16384000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5226747242894417317/128000000000000000) := imul_nn (668387648270568273/16384000000000000) (5226747242894417317/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1622991/524288) (1643569/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1595/512) (10289/524288) (by norm_num) hx19
  have hc19r : (-625106159/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989429291/10000000000) := cos_encl2 _ (1595/512) (isub (-625106159/625000000) (-9989429291/10000000000) (imul_py (-9996526407/10000000000) (-2498650357/2500000000) pt237.1 hd19.1 (by norm_num)) (imul_px (-5172137/10000000000) (5172137/10000000000) pt237.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (67322581/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (459731199/10000000000) := sin_encl2 _ (1595/512) (iadd (67322581/10000000000) (459731199/10000000000) (imul_nn (131750757/5000000000) (131776133/5000000000) pt237.2 hd19.1 (by norm_num)) (imul_nx (-196178933/10000000000) (196178933/10000000000) pt237.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-625106159/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9989429291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (67322581/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (459731199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1046420423/5000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-2042736073/10000000000) := imul_px (-1046420423/5000000000) (-2042736073/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (6883389/5000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (24049521/2500000000) := imul_nn (6883389/5000000000) (24049521/2500000000) hp19 hs19 (by norm_num)
  have hS19 : (-1000197487/10000000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (123591807/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (3876753201/10000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (2739259913/5000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3337207/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (3416237/16777216) := rpow_mid 20 (by norm_num) rp175 rp176 h1 h2
  have hx20r : (680031226096542123/16384000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42542394016752950287/1024000000000000000) := imul_nn (680031226096542123/16384000000000000) (42542394016752950287/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1995805/524288) (2016739/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (7837/2048) (10467/524288) (by norm_num) hx20
  have hc20r : (-196752051/250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7615901509/10000000000) := cos_encl2 _ (7837/2048) (isub (-196752051/250000000) (-7615901509/10000000000) (imul_py (-7743763383/10000000000) (-3871110083/5000000000) pt238.1 hd20.1 (by norm_num)) (imul_nx (-126318657/10000000000) (126318657/10000000000) pt238.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-6481851037/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1234278749/2000000000) := sin_encl2 _ (7837/2048) (iadd (-6481851037/10000000000) (-1234278749/2000000000) (imul_py (-1265450571/2000000000) (-6325991927/10000000000) pt238.2 hd20.1 (by norm_num)) (imul_nx (-77299091/5000000000) (77299091/5000000000) pt238.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-196752051/250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7615901509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-6481851037/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1234278749/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-801267191/5000000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-189362763/1250000000) := imul_px (-801267191/5000000000) (-189362763/1250000000) hp20 hc20 (by norm_num)
  have hi20 : (-1319857797/10000000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-1227570677/10000000000) := imul_px (-1319857797/10000000000) (-1227570677/10000000000) hp20 hs20 (by norm_num)
  have hS20 : (-2602731869/10000000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-255133719/2500000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (639223851/2500000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (4250949149/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3250579/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (3328827/16777216) := rpow_mid 21 (by norm_num) rp178 rp179 h1 h2
  have hx21r : (691106593363003187/16384000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (270220394613269177/6400000000000000) := imul_nn (691106593363003187/16384000000000000) (270220394613269177/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4700433/1048576) (4742895/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4611/1024) (21231/1048576) (by norm_num) hx21
  have hc21r : (-1138679809/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-470208747/2500000000) := cos_encl2 _ (4611/1024) (isub (-1138679809/5000000000) (-470208747/2500000000) (imul_py (-519827603/2500000000) (-1039442097/5000000000) pt239.1 hd21.1 (by norm_num)) (imul_nx (-99024603/5000000000) (99024603/5000000000) pt239.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9823535629/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9737329123/10000000000) := sin_encl2 _ (4611/1024) (iadd (-9823535629/10000000000) (-9737329123/10000000000) (imul_py (-78251479/80000000) (-9779429877/10000000000) pt239.2 hd21.1 (by norm_num)) (imul_nx (-21050377/5000000000) (21050377/5000000000) pt239.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-1138679809/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-470208747/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9823535629/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9737329123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-451859009/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-364411039/10000000000) := imul_px (-451859009/10000000000) (-364411039/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-1949122587/10000000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-1886603687/10000000000) := imul_px (-1949122587/10000000000) (-1886603687/10000000000) hp21 hs21 (by norm_num)
  have hS21 : (-1527295439/5000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-276989183/2000000000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (607772817/10000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (1182172731/5000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3170077/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (3247567/16777216) := rpow_mid 22 (by norm_num) rp241 rp242 h1 h2
  have hx22r : (701666636912123671/16384000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (43895893880154183813/1024000000000000000) := imul_nn (701666636912123671/16384000000000000) (43895893880154183813/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1343997/262144) (1354755/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (5271/1024) (5379/262144) (by norm_num) hx22
  have hc22r : (1611117/4000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (440083333/1000000000) := cos_encl2 _ (5271/1024) (isub (1611117/4000000) (440083333/1000000000) (imul_nn (4213869269/10000000000) (4214756561/10000000000) pt240.1 hd22.1 (by norm_num)) (imul_nx (-186076769/10000000000) (186076769/10000000000) pt240.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-9154880837/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8980004413/10000000000) := sin_encl2 _ (5271/1024) (iadd (-9154880837/10000000000) (-8980004413/10000000000) (imul_py (-1813679433/2000000000) (-1813297617/2000000000) pt240.2 hd22.1 (by norm_num)) (imul_px (-10810459/1250000000) (10810459/1250000000) pt240.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1611117/4000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (440083333/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-9154880837/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8980004413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (761056683/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (851869649/10000000000) := imul_nn (761056683/10000000000) (851869649/10000000000) hp22 hc22 (by norm_num)
  have hi22 : (-1772110993/10000000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-1696783629/10000000000) := imul_px (-1772110993/10000000000) (-1696783629/10000000000) hp22 hs22 (by norm_num)
  have hS22 : (-458706839/2000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-266538133/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-1137049/9765625) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (667561833/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (1547509/8388608) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3171775/16777216) := rpow_mid 23 (by norm_num) rp244 rp245 h1 h2
  have hx23r : (355878593507851381/8192000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44527153360422597447/1024000000000000000) := imul_nn (355878593507851381/8192000000000000) (44527153360422597447/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3010933/524288) (3032715/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (2951/512) (10891/524288) (by norm_num) hx23
  have hc23r : (1715121333/2000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4391868643/5000000000) := cos_encl2 _ (2951/512) (isub (1715121333/2000000000) (4391868643/5000000000) (imul_nn (4339367761/5000000000) (8680608429/10000000000) pt243.1 hd23.1 (by norm_num)) (imul_nx (-103128857/10000000000) (103128857/10000000000) pt243.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-40194531/78125000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-478318541/1000000000) := sin_encl2 _ (2951/512) (iadd (-40194531/78125000) (-478318541/1000000000) (imul_py (-2482289131/5000000000) (-1240876779/2500000000) pt243.2 hd23.1 (by norm_num)) (imul_px (-90160853/5000000000) (90160853/5000000000) pt243.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1715121333/2000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4391868643/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-40194531/78125000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-478318541/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (395501509/2500000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1660587689/10000000000) := imul_nn (395501509/2500000000) (1660587689/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-243164079/2500000000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-882389839/10000000000) := imul_px (-243164079/2500000000) (-882389839/10000000000) hp23 hs23 (by norm_num)
  have hS23 : (-711528159/10000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1127511423/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-534248623/2500000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-107414003/5000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (3024819/16777216) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (1550433/8388608) := rpow_mid 24 (by norm_num) rp247 rp248 h1 h2
  have hx24r : (721418219488769227/16384000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (45131542444783919443/1024000000000000000) := imul_nn (721418219488769227/16384000000000000) (45131542444783919443/1024000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (6441/131072) (11991/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (9/128) (2775/131072) (by norm_num) hx24
  have hc24r : (4979090653/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990164943/10000000000) := cos_encl2 _ (9/128) (isub (4979090653/5000000000) (9990164943/10000000000) (imul_nn (1246631913/1250000000) (1995058189/2000000000) pt246.1 hd24.1 (by norm_num)) (imul_px (-7436999/5000000000) (7436999/5000000000) pt246.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (122798941/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (228434589/2500000000) := sin_encl2 _ (9/128) (iadd (122798941/2500000000) (228434589/2500000000) (imul_nn (702388333/10000000000) (702545787/10000000000) pt246.2 hd24.1 (by norm_num)) (imul_px (-211192569/10000000000) (211192569/10000000000) pt246.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4979090653/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9990164943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (122798941/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (228434589/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (1795392991/10000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (184644239/1000000000) := imul_nn (1795392991/10000000000) (184644239/1000000000) hp24 hc24 (by norm_num)
  have hi24 : (44279643/5000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (168882621/10000000000) := imul_nn (44279643/5000000000) (168882621/10000000000) hp24 hs24 (by norm_num)
  have hS24 : (4233847/39062500) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (2973953813/10000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1024217603/5000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-9189077/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-27880817/200000000) (-249796973/5000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-28408035509/10000000000) (-636572411/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (5386178973/1250000000) (553932717/125000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (531494217/400000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (43178451003/10000000000) := iadd (531494217/400000000) (43178451003/10000000000) (iadd (-29802076359/10000000000) (-1136166357/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (7508463039/5000000000) (41243279393/10000000000) hT hS24 (by norm_num)
  have f2 := imul_nx (423559/200000000) (960204003/10000000000) hM hI24 (by norm_num)
  have f3 := icmul (132838929/625000000) (506647863/1250000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (10003539171/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (39096678579/10000000000) := isub (10003539171/10000000000) (39096678579/10000000000) (isub (562268883/400000000) (41222101443/10000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (17/32) ≤ σ ∧ σ ≤ (69/128) := ⟨h1, h2⟩
  have h2s : (1/16) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (5/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-865519871/10000000000) (-206890989/2500000000) hM hr24 (by norm_num)
  have u2 := imul_nn (1226987177/10000000000) (292761487/1250000000) hT hi24 (by norm_num)
  have hY := iadd (180733653/5000000000) (75726397/500000000) u1 u2 (by norm_num)
  have v1 := imul_nn (3109391853/1250000000) (25606765997/10000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-79163729/10000000000) (-8164059/2000000000) hM hi24 (by norm_num)
  have hYI := isub (24915955119/10000000000) (12842964863/5000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2526855469/10000000000) (-612182617/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-962893300057/5000000000) (-961026784181/5000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1082420349/1250000000) (5417251587/5000000000) hT h2s (by norm_num)
  have g1 := imul_py (-71117080251/2000000000) (-10783879703/312500000) hw hr24 (by norm_num)
  have g2 := imul_nn (38343349/5000000000) (18297593/1000000000) hwi hi24 (by norm_num)
  have hZ := iadd (-355508714557/10000000000) (-172450587283/5000000000) g1 g2 (by norm_num)
  have g3 := imul_nn (777347963/5000000000) (1000264297/5000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-8130797213/2500000000) (-8510784583/5000000000) hw hi24 (by norm_num)
  have hZI := isub (4644066273/2500000000) (17261858723/5000000000) g3 g4 (by norm_num)
  have hPR2 : (2823921549/2500000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (10450035957/2500000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-693731193/2500000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (26758575039/10000000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2823921549/2500000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 24 σ t (17/32) (69/128) (14201/1024) (1550433/8388608) (2823921549/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile7 (σ t : ℝ) (h1 : (69/128) ≤ σ) (h2 : σ ≤ (35/64)) (h3 : (28375/2048) ≤ t) (h4 : t ≤ (14201/1024)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (28375/2048) ≤ t ∧ t ≤ (14201/1024) := ⟨h3, h4⟩
  have hM : (-59/128) ≤ σ - 1 ∧ σ - 1 ≤ (-29/64) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5742011/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (721649/1048576) := rpow_mid 2 (by norm_num) rp180 rp181 h1 h2
  have hx2r : (78672204993448089/8192000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (4921691555572201817/512000000000000000) := imul_nn (78672204993448089/8192000000000000) (4921691555572201817/512000000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (3481187/1048576) (3491229/1048576) hx2r (by norm_num)
  have hd2 := dtrig _ (6809/2048) (5021/1048576) (by norm_num) hx2
  have hc2r : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-982398151/1000000000) := cos_encl2 _ (6809/2048) (isub (-1968306579/2000000000) (-982398151/1000000000) (imul_py (-9832813567/10000000000) (-4916350419/5000000000) pt220.1 hd2.1 (by norm_num)) (imul_nx (-272479/312500000) (272479/312500000) pt220.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1773823301/10000000000) := sin_encl2 _ (6809/2048) (iadd (-467002761/2500000000) (-1773823301/10000000000) (imul_py (-1820927611/10000000000) (-910453367/5000000000) pt220.2 hd2.1 (by norm_num)) (imul_nx (-47083433/10000000000) (47083433/10000000000) pt220.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-1968306579/2000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-982398151/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-467002761/2500000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1773823301/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-1693280309/2500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6724525677/10000000000) := imul_px (-1693280309/2500000000) (-6724525677/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1285599043/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-242836783/2000000000) := imul_px (-1285599043/10000000000) (-242836783/2000000000) hp2 hs2 (by norm_num)
  have hS2 : (806719691/2500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3275474323/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1285599043/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-242836783/2000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9200133/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9279441/16777216) := rpow_mid 3 (by norm_num) rp182 rp183 h1 h2
  have hx3r : (124692494763724703/8192000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (15601393111388454799/1024000000000000000) := imul_nn (124692494763724703/8192000000000000) (15601393111388454799/1024000000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (2783813/1048576) (2799035/1048576) hx3r (by norm_num)
  have hd3 := dtrig _ (1363/512) (7611/1048576) (by norm_num) hx3
  have hc3r : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4419307929/5000000000) := cos_encl2 _ (1363/512) (isub (-1781163747/2000000000) (-4419307929/5000000000) (imul_py (-2218083539/2500000000) (-8872100437/10000000000) pt221.1 hd3.1 (by norm_num)) (imul_px (-33484579/10000000000) (33484579/10000000000) pt221.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4677606933/10000000000) := sin_encl2 _ (1363/512) (iadd (4548687237/10000000000) (4677606933/10000000000) (imul_nn (4613086323/10000000000) (4613207847/10000000000) pt221.2 hd3.1 (by norm_num)) (imul_nx (-32199543/5000000000) (32199543/5000000000) pt221.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-1781163747/2000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-4419307929/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4548687237/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4677606933/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-1231447153/2500000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-969367521/2000000000) := imul_px (-1231447153/2500000000) (-969367521/2000000000) hp3 hc3 (by norm_num)
  have hi3 : (2494366619/10000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (161698377/625000000) := imul_nn (2494366619/10000000000) (161698377/625000000) hp3 hs3 (by norm_num)
  have hS3 : (-212363731/1250000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-785681641/5000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (151095947/1250000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1372990117/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3930413/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (3973215/8388608) := rpow_mid 4 (by norm_num) rp184 rp185 h1 h2
  have hx4r : (157344409987001733/8192000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (984338311113809839/51200000000000000) := imul_nn (157344409987001733/8192000000000000) (984338311113809839/51200000000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (187445/524288) (197067/524288) hx4r (by norm_num)
  have hd4 := dtrig _ (751/2048) (4811/524288) (by norm_num) hx4
  have hc4r : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (9368058961/10000000000) := cos_encl2 _ (751/2048) (isub (930186557/1000000000) (9368058961/10000000000) (imul_nn (9334765751/10000000000) (466757939/500000000) pt222.1 hd4.1 (by norm_num)) (imul_px (-32900181/10000000000) (32900181/10000000000) pt222.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1835511191/5000000000) := sin_encl2 _ (751/2048) (iadd (437443481/1250000000) (1835511191/5000000000) (imul_nn (3585209639/10000000000) (3585360591/10000000000) pt222.2 hd4.1 (by norm_num)) (imul_px (-85661791/10000000000) (85661791/10000000000) pt222.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (930186557/1000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (9368058961/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (437443481/1250000000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (1835511191/5000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (1089578073/2500000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (2218563103/5000000000) := imul_nn (1089578073/2500000000) (2218563103/5000000000) hp4 hc4 (by norm_num)
  have hi4 : (819842121/5000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (173875823/1000000000) := imul_nn (819842121/5000000000) (173875823/1000000000) hp4 hs4 (by norm_num)
  have hS4 : (664850611/2500000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (716440731/2500000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1424225909/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3111748347/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (6957777/16777216) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (1761455/4194304) := rpow_mid 5 (by norm_num) rp186 rp187 h1 h2
  have hx5r : (365342406122328909/16384000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (2285562779448929299/102400000000000000) := imul_nn (365342406122328909/16384000000000000) (2285562779448929299/102400000000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3616719/1048576) (3639345/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3543/1024) (11313/1048576) (by norm_num) hx5
  have hc5r : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9463150443/10000000000) := cos_encl2 _ (3543/1024) (isub (-9531245551/10000000000) (-9463150443/10000000000) (imul_py (-1187184297/1250000000) (-4748460809/5000000000) pt223.1 hd5.1 (by norm_num)) (imul_nx (-1350847/400000000) (1350847/400000000) pt223.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-378440369/1250000000) := sin_encl2 _ (3543/1024) (iadd (-3232640067/10000000000) (-378440369/1250000000) (imul_py (-3130172599/10000000000) (-156499521/500000000) pt223.2 hd5.1 (by norm_num)) (imul_nx (-25616867/2500000000) (25616867/2500000000) pt223.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-9531245551/10000000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-9463150443/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-3232640067/10000000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-378440369/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-2001388089/5000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-3924518257/10000000000) := imul_px (-2001388089/5000000000) (-3924518257/10000000000) hp5 hc5 (by norm_num)
  have hi5 : (-271518231/2000000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-1255561683/10000000000) := imul_px (-271518231/2000000000) (-1255561683/10000000000) hp5 hs5 (by norm_num)
  have hS5 : (-671686867/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-1058755333/10000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (1490860663/10000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (232023333/1250000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (6297501/16777216) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6386279/16777216) := rpow_mid 6 (by norm_num) rp188 rp189 h1 h2
  have hx6r : (406729399514556467/16384000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (5088955244504049589/204800000000000000) := imul_nn (406729399514556467/16384000000000000) (5088955244504049589/204800000000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (783125/131072) (786283/131072) hx6r (by norm_num)
  have hd6 := dtrig _ (12261/2048) (1579/131072) (by norm_num) hx6
  have hc6r : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4799607581/5000000000) := cos_encl2 _ (12261/2048) (isub (9528155883/10000000000) (4799607581/5000000000) (imul_nn (382533541/400000000) (239100813/250000000) pt224.1 hd6.1 (by norm_num)) (imul_nx (-17591321/5000000000) (17591321/5000000000) pt224.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-561013081/2000000000) := sin_encl2 _ (12261/2048) (iadd (-23716481/78125000) (-561013081/2000000000) (imul_py (-2920493447/10000000000) (-1460140763/5000000000) pt224.2 hd6.1 (by norm_num)) (imul_px (-115216121/10000000000) (115216121/10000000000) pt224.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (9528155883/10000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4799607581/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-23716481/78125000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-561013081/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (1788245773/5000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (1826979703/5000000000) := imul_nn (1788245773/5000000000) (1826979703/5000000000) hp6 hc6 (by norm_num)
  have hi6 : (-1155548589/10000000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-52645511/500000000) := imul_px (-1155548589/10000000000) (-52645511/500000000) hp6 hs6 (by norm_num)
  have hS6 : (558279453/2500000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (2595204073/10000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (167656037/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (200819111/2500000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (723547/2097152) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (2938525/8388608) := rpow_mid 7 (by norm_num) rp190 rp191 h1 h2
  have hx7r : (441721603835344033/16384000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (6908467506686788251/256000000000000000) := imul_nn (441721603835344033/16384000000000000) (6908467506686788251/256000000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (958295/524288) (971945/524288) hx7r (by norm_num)
  have hd7 := dtrig _ (1885/1024) (6825/524288) (by norm_num) hx7
  have hc7r : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-127092999/500000000) := cos_encl2 _ (1885/1024) (isub (-1396502533/5000000000) (-127092999/500000000) (imul_py (-1333772767/5000000000) (-333414939/1250000000) pt225.1 hd7.1 (by norm_num)) (imul_px (-31364883/2500000000) (31364883/2500000000) pt225.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (967237017/1000000000) := sin_encl2 _ (1885/1024) (iadd (4801051601/5000000000) (967237017/1000000000) (imul_nn (2409207097/2500000000) (1204705623/1250000000) pt225.2 hd7.1 (by norm_num)) (imul_nx (-17362593/5000000000) (17362593/5000000000) pt225.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-1396502533/5000000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-127092999/500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4801051601/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (967237017/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-122298527/1250000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-876977521/10000000000) := imul_px (-122298527/1250000000) (-876977521/10000000000) hp7 hc7 (by norm_num)
  have hi7 : (3312860949/10000000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (1694113109/5000000000) := imul_nn (3312860949/10000000000) (1694113109/5000000000) hp7 hs7 (by norm_num)
  have hS7 : (313682399/2500000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (214778319/1250000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (3648173023/10000000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (2095751331/5000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (672593/2097152) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5468877/16777216) := rpow_mid 8 (by norm_num) rp192 rp193 h1 h2
  have hx8r : (472033229961110527/16384000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (29530149333408004127/1024000000000000000) := imul_nn (472033229961110527/16384000000000000) (29530149333408004127/1024000000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (1928075/524288) (1942645/524288) hx8r (by norm_num)
  have hd8 := dtrig _ (945/256) (7285/524288) (by norm_num) hx8
  have hc8r : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4226395401/5000000000) := cos_encl2 _ (945/256) (isub (-8598824871/10000000000) (-4226395401/5000000000) (imul_py (-8526219381/10000000000) (-2131349073/2500000000) pt226.1 hd8.1 (by norm_num)) (imul_nx (-7260549/1000000000) (7260549/1000000000) pt226.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5106306519/10000000000) := sin_encl2 _ (945/256) (iadd (-2671877589/5000000000) (-5106306519/10000000000) (imul_py (-5225283063/10000000000) (-2612389317/5000000000) pt226.2 hd8.1 (by norm_num)) (imul_nx (-23694423/2000000000) (23694423/2000000000) pt226.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8598824871/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4226395401/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2671877589/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-5106306519/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2802962993/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-2710956537/10000000000) := imul_px (-2802962993/10000000000) (-2710956537/10000000000) hp8 hc8 (by norm_num)
  have hi8 : (-217738299/1250000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-1637681017/10000000000) := imul_px (-217738299/1250000000) (-1637681017/10000000000) hp8 hs8 (by norm_num)
  have hS8 : (-1548233397/10000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-198545997/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1906266631/10000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (510764329/2000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (5045083/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (5132439/16777216) := rpow_mid 9 (by norm_num) rp194 rp195 h1 h2
  have hx9r : (124692494763777367/4096000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (31202786222764313311/1024000000000000000) := imul_nn (124692494763777367/4096000000000000) (31202786222764313311/1024000000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (2783813/524288) (2799035/524288) hx9r (by norm_num)
  have hd9 := dtrig _ (1363/256) (7611/524288) (by norm_num) hx9
  have hc9r : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (5862497221/10000000000) := cos_encl2 _ (1363/256) (isub (140605573/250000000) (5862497221/10000000000) (imul_nn (5743057467/10000000000) (2871831337/5000000000) pt227.1 hd9.1 (by norm_num)) (imul_nx (-118834547/10000000000) (118834547/10000000000) pt227.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8101741979/10000000000) := sin_encl2 _ (1363/256) (iadd (-8269364087/10000000000) (-8101741979/10000000000) (imul_py (-8185984309/10000000000) (-8185121757/10000000000) pt227.2 hd9.1 (by norm_num)) (imul_px (-41689889/5000000000) (41689889/5000000000) pt227.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (140605573/250000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (5862497221/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-8269364087/10000000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-8101741979/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1691262211/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (358687751/2000000000) := imul_nn (1691262211/10000000000) (358687751/2000000000) hp9 hc9 (by norm_num)
  have hi9 : (-39527199/156250000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2436277909/10000000000) := imul_px (-39527199/156250000) (-2436277909/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (71514407/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (80070877/1000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-124694821/2000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (14692967/1250000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2381303/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4849061/16777216) := rpow_mid 10 (by norm_num) rp196 rp197 h1 h2
  have hx10r : (52268681610943597/1638400000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (16349505452810557269/512000000000000000) := imul_nn (52268681610943597/1638400000000000) (16349505452810557269/512000000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (31865/65536) (33863/65536) hx10r (by norm_num)
  have hd10 := dtrig _ (1027/2048) (999/65536) (by norm_num) hx10
  have hc10r : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (8842070629/10000000000) := cos_encl2 _ (1027/2048) (isub (869449733/1000000000) (8842070629/10000000000) (imul_nn (2191943647/2500000000) (8768793371/10000000000) pt228.1 hd10.1 (by norm_num)) (imul_px (-36638629/5000000000) (36638629/5000000000) pt228.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (247038641/500000000) := sin_encl2 _ (1027/2048) (iadd (233643979/500000000) (247038641/500000000) (imul_nn (1201636737/2500000000) (1201776363/2500000000) pt228.2 hd10.1 (by norm_num)) (imul_px (-16708421/1250000000) (16708421/1250000000) pt228.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (869449733/1000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (8842070629/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (233643979/500000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (247038641/500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (308517107/1250000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (638898311/2500000000) := imul_nn (308517107/1250000000) (638898311/2500000000) hp10 hc10 (by norm_num)
  have hi10 : (265301279/2000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (357003641/2500000000) := imul_nn (265301279/2000000000) (357003641/2500000000) hp10 hs10 (by norm_num)
  have hS10 : (261116567/1000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (1678151007/5000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (70303229/1000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (15455583/100000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (1130181/4194304) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4606217/16777216) := rpow_mid 11 (by norm_num) rp198 rp199 h1 h2
  have hx11r : (272161113462508759/8192000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (34052510769022333863/1024000000000000000) := imul_nn (272161113462508759/8192000000000000) (34052510769022333863/1024000000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (236829/131072) (240995/131072) hx11r (by norm_num)
  have hd11 := dtrig _ (3733/2048) (2083/131072) (by norm_num) hx11
  have hc11r : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2338784677/10000000000) := cos_encl2 _ (3733/2048) (isub (-2646904651/10000000000) (-2338784677/10000000000) (imul_py (-2493002071/10000000000) (-2492687257/10000000000) pt229.1 hd11.1 (by norm_num)) (imul_px (-7695129/500000000) (7695129/500000000) pt229.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2430970347/2500000000) := sin_encl2 _ (3733/2048) (iadd (602713797/625000000) (2430970347/2500000000) (imul_nn (9683039613/10000000000) (9684262527/10000000000) pt229.2 hd11.1 (by norm_num)) (imul_nx (-39618861/10000000000) (39618861/10000000000) pt229.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2646904651/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-2338784677/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (602713797/625000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (2430970347/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-90839097/1250000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-63019991/1000000000) := imul_px (-90839097/1250000000) (-63019991/1000000000) hp11 hc11 (by norm_num)
  have hi11 : (259847901/1000000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (166856899/625000000) := imul_nn (259847901/1000000000) (166856899/625000000) hp11 hs11 (by norm_num)
  have hS11 : (942226447/5000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (340762763/1250000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (33015113/100000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (1053817171/2500000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2155323/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4395153/16777216) := rpow_mid 12 (by norm_num) rp200 rp201 h1 h2
  have hx12r : (564073809501663301/16384000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (35288159333652069493/1024000000000000000) := imul_nn (564073809501663301/16384000000000000) (35288159333652069493/1024000000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (3158733/1048576) (3193139/1048576) hx12r (by norm_num)
  have hd12 := dtrig _ (6203/2048) (17203/1048576) (by norm_num) hx12
  have hc12r : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2479166177/2500000000) := cos_encl2 _ (6203/2048) (isub (-9954930387/10000000000) (-2479166177/2500000000) (imul_py (-993646617/1000000000) (-397405157/400000000) pt230.1 hd12.1 (by norm_num)) (imul_px (-18464217/10000000000) (18464217/10000000000) pt230.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (161058663/1250000000) := sin_encl2 _ (6203/2048) (iadd (481140667/5000000000) (161058663/1250000000) (imul_nn (1125299587/10000000000) (1125451051/10000000000) pt230.2 hd12.1 (by norm_num)) (imul_nx (-163018253/10000000000) (163018253/10000000000) pt230.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9954930387/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-2479166177/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (481140667/5000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (161058663/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1303954189/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-1273966761/5000000000) := imul_px (-1303954189/5000000000) (-1273966761/5000000000) hp12 hc12 (by norm_num)
  have hi12 : (7726353/312500000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (8438557/250000000) := imul_nn (7726353/312500000) (8438557/250000000) hp12 hs12 (by norm_num)
  have hS12 : (-180863871/2500000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (89084291/5000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (887188649/2500000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1138202741/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (4126025/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (526193/2097152) := rpow_mid 13 (by norm_num) rp202 rp203 h1 h2
  have hx13r : (582243504143555973/16384000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (3642484582532396843/102400000000000000) := imul_nn (582243504143555973/16384000000000000) (3642484582532396843/102400000000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (4321337/1048576) (4357063/1048576) hx13r (by norm_num)
  have hd13 := dtrig _ (8475/2048) (17863/1048576) (by norm_num) hx13
  have hc13r : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-5287855653/10000000000) := cos_encl2 _ (8475/2048) (isub (-2787355951/5000000000) (-5287855653/10000000000) (imul_py (-5431677857/10000000000) (-2715444849/5000000000) pt231.1 hd13.1 (by norm_num)) (imul_nx (-28606809/2000000000) (28606809/2000000000) pt231.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8302492167/10000000000) := sin_encl2 _ (8475/2048) (iadd (-4244386511/5000000000) (-8302492167/10000000000) (imul_py (-8396241759/10000000000) (-839502343/1000000000) pt231.2 hd13.1 (by norm_num)) (imul_nx (-92531263/10000000000) (92531263/10000000000) pt231.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-2787355951/5000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-5287855653/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-4244386511/5000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8302492167/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-87421369/625000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-650221843/5000000000) := imul_px (-87421369/625000000) (-650221843/5000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2129904243/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-2041834011/10000000000) := imul_px (-2129904243/10000000000) (-2041834011/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-530549347/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-35071097/312500000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1418850353/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2510976953/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (3962149/16777216) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (4044693/16777216) := rpow_mid 14 (by norm_num) rp204 rp205 h1 h2
  have hx14r : (7488325172780633/204800000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (4684656642234871819/128000000000000000) := imul_nn (7488325172780633/204800000000000) (4684656642234871819/128000000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (674771/131072) (679341/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (10579/2048) (2285/131072) (by norm_num) hx14
  have hc14r : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4534630871/10000000000) := cos_encl2 _ (10579/2048) (isub (4220490227/10000000000) (4534630871/10000000000) (imul_nn (4377227921/10000000000) (4377893177/10000000000) pt232.1 hd14.1 (by norm_num)) (imul_nx (-78368847/5000000000) (78368847/5000000000) pt232.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1114136143/1250000000) := sin_encl2 _ (10579/2048) (iadd (-1813419289/2000000000) (-1114136143/1250000000) (imul_py (-280961747/312500000) (-1797881937/2000000000) pt232.2 hd14.1 (by norm_num)) (imul_px (-76320541/10000000000) (76320541/10000000000) pt232.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (4220490227/10000000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4534630871/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-1813419289/2000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-1114136143/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (498360727/5000000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (10932201/100000000) := imul_nn (498360727/5000000000) (10932201/100000000) hp14 hc14 (by norm_num)
  have hi14 : (-273239773/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2104937269/10000000000) := imul_px (-273239773/1250000000) (-2104937269/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-562737967/5000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (-7263751/2500000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-767067831/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (101509921/2500000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3815441/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (974257/4194304) := rpow_mid 15 (by norm_num) rp206 rp207 h1 h2
  have hx15r : (614727395649988517/16384000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (150222737913535859/4000000000000000) := imul_nn (614727395649988517/16384000000000000) (150222737913535859/4000000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6400563/1048576) (6438349/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (6269/1024) (18893/1048576) (by norm_num) hx15
  have hc15r : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (309356069/312500000) := cos_encl2 _ (6269/1024) (isub (9839984229/10000000000) (309356069/312500000) (imul_nn (9868888129/10000000000) (2467622577/2500000000) pt233.1 hd15.1 (by norm_num)) (imul_nx (-289039/100000000) (289039/100000000) pt233.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-356521/2500000) := sin_encl2 _ (6269/1024) (iadd (-1782032819/10000000000) (-356521/2500000) (imul_py (-802094303/5000000000) (-1603928213/10000000000) pt233.2 hd15.1 (by norm_num)) (imul_px (-177844213/10000000000) (177844213/10000000000) pt233.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9839984229/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (309356069/312500000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-1782032819/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-356521/2500000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (2237789587/10000000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (1149720443/5000000000) := imul_nn (2237789587/10000000000) (1149720443/5000000000) hp15 hc15 (by norm_num)
  have hi15 : (-51741539/1250000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-162158589/5000000000) := imul_px (-51741539/1250000000) (-162158589/5000000000) hp15 hs15 (by norm_num)
  have hS15 : (1112313653/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1135192941/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1181000143/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (40861253/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3683125/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (940945/4194304) := rpow_mid 16 (by norm_num) rp208 rp209 h1 h2
  have hx16r : (314688819974108567/8192000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (9843383111134959969/256000000000000000) := imul_nn (314688819974108567/8192000000000000) (9843383111134959969/256000000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (187445/262144) (197067/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (751/1024) (4811/262144) (by norm_num) hx16
  have hc16r : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1887972313/2500000000) := cos_encl2 _ (751/1024) (isub (3652467709/5000000000) (1887972313/2500000000) (imul_nn (3713893391/5000000000) (116078717/156250000) pt234.1 hd16.1 (by norm_num)) (imul_px (-30712841/2500000000) (30712841/2500000000) pt234.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6830323561/10000000000) := sin_encl2 _ (751/1024) (iadd (1280569/1953125) (6830323561/10000000000) (imul_nn (3346427381/5000000000) (6693982079/10000000000) pt234.2 hd16.1 (by norm_num)) (imul_px (-68170741/5000000000) (68170741/5000000000) pt234.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3652467709/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (1887972313/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (1280569/1953125) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6830323561/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1603662387/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (847090773/5000000000) := imul_nn (1603662387/10000000000) (847090773/5000000000) hp16 hc16 (by norm_num)
  have hi16 : (1439360259/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (766153193/5000000000) := imul_nn (1439360259/10000000000) (766153193/5000000000) hp16 hs16 (by norm_num)
  have hS16 : (67899401/250000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (991141857/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (64590029/2500000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (403507223/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3563017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1821383/8388608) := rpow_mid 17 (by norm_num) rp210 rp211 h1 h2
  have hx17r : (160784857275136913/4096000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (40234462698955033311/1024000000000000000) := imul_nn (160784857275136913/4096000000000000) (40234462698955033311/1024000000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (1630535/1048576) (1669817/1048576) hx17r (by norm_num)
  have hd17 := dtrig _ (3223/2048) (19641/1048576) (by norm_num) hx17
  have hc17r : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (78987069/5000000000) := cos_encl2 _ (3223/2048) (isub (-43330349/2000000000) (78987069/5000000000) (imul_py (-14670689/5000000000) (-29336229/10000000000) pt235.1 hd17.1 (by norm_num)) (imul_px (-187310367/10000000000) (187310367/10000000000) pt235.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (1250063319/1250000000) := sin_encl2 _ (3223/2048) (iadd (999765309/1000000000) (1250063319/1250000000) (imul_nn (9998202687/10000000000) (1999991391/2000000000) pt235.2 hd17.1 (by norm_num)) (imul_nx (-549597/10000000000) (549597/10000000000) pt235.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (-43330349/2000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (78987069/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (999765309/1000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (1250063319/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (-23520339/5000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (34300257/10000000000) := imul_px (-23520339/5000000000) (34300257/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (2123225207/10000000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (54284193/250000000) := imul_nn (2123225207/10000000000) (54284193/250000000) hp17 hs17 (by norm_num)
  have hS17 : (1334467681/5000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (799773537/2000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2381585323/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (946349153/2500000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3453365/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3532237/16777216) := rpow_mid 18 (by norm_num) rp212 rp213 h1 h2
  have hx18r : (82014298630276981/2048000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (2052308466694807453/51200000000000000) := imul_nn (82014298630276981/2048000000000000) (2052308466694807453/51200000000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (615233/262144) (625343/262144) hx18r (by norm_num)
  have hd18 := dtrig _ (2423/1024) (5055/262144) (by norm_num) hx18
  have hc18r : (-3638259891/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-3502615113/5000000000) := cos_encl2 _ (2423/1024) (isub (-3638259891/5000000000) (-3502615113/5000000000) (imul_py (-1785384723/2500000000) (-1785052779/2500000000) pt236.1 hd18.1 (by norm_num)) (imul_px (-13498089/1000000000) (13498089/1000000000) pt236.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (1372174693/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (7137599703/10000000000) := sin_encl2 _ (2423/1024) (iadd (1372174693/2000000000) (7137599703/10000000000) (imul_nn (874823233/1250000000) (874985913/1250000000) pt236.2 hd18.1 (by norm_num)) (imul_nx (-137712399/10000000000) (137712399/10000000000) pt236.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-3638259891/5000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-3502615113/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (1372174693/2000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (7137599703/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-153198197/1000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-144193273/1000000000) := imul_px (-153198197/1000000000) (-144193273/1000000000) hp18 hc18 (by norm_num)
  have hi18 : (706109413/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1502734051/10000000000) := imul_nn (706109413/5000000000) (1502734051/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (71059587/625000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (511386991/2000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3793804149/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5288130663/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1676375/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (1715387/8388608) := rpow_mid 19 (by norm_num) rp214 rp215 h1 h2
  have hx19r : (668387648270568273/16384000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (5226747242894417317/128000000000000000) := imul_nn (668387648270568273/16384000000000000) (5226747242894417317/128000000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (1622991/524288) (1643569/524288) hx19r (by norm_num)
  have hd19 := dtrig _ (1595/512) (10289/524288) (by norm_num) hx19
  have hc19r : (-625106159/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9989429291/10000000000) := cos_encl2 _ (1595/512) (isub (-625106159/625000000) (-9989429291/10000000000) (imul_py (-9996526407/10000000000) (-2498650357/2500000000) pt237.1 hd19.1 (by norm_num)) (imul_px (-5172137/10000000000) (5172137/10000000000) pt237.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (67322581/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (459731199/10000000000) := sin_encl2 _ (1595/512) (iadd (67322581/10000000000) (459731199/10000000000) (imul_nn (131750757/5000000000) (131776133/5000000000) pt237.2 hd19.1 (by norm_num)) (imul_nx (-196178933/10000000000) (196178933/10000000000) pt237.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-625106159/625000000) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-9989429291/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (67322581/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (459731199/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-255655999/1250000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-998141141/5000000000) := imul_px (-255655999/1250000000) (-998141141/5000000000) hp19 hc19 (by norm_num)
  have hi19 : (13453709/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (2937827/312500000) := imul_nn (13453709/10000000000) (2937827/312500000) hp19 hs19 (by norm_num)
  have hS19 : (-4541473/50000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (560652673/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1903628929/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5382141127/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have hL20 := logb20
  have hp20 : (3260009/16777216) ≤ (((20:ℕ)):ℝ)^(-σ) ∧ (((20:ℕ)):ℝ)^(-σ) ≤ (834303/4194304) := rpow_mid 20 (by norm_num) rp216 rp217 h1 h2
  have hx20r : (680031226096542123/16384000000000000) ≤ t * Real.log (((20:ℕ)):ℝ) ∧ t * Real.log (((20:ℕ)):ℝ) ≤ (42542394016752950287/1024000000000000000) := imul_nn (680031226096542123/16384000000000000) (42542394016752950287/1024000000000000000) hT hL20 (by norm_num)
  have hx20 := ared 6 (1995805/524288) (2016739/524288) hx20r (by norm_num)
  have hd20 := dtrig _ (7837/2048) (10467/524288) (by norm_num) hx20
  have hc20r : (-196752051/250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-7615901509/10000000000) := cos_encl2 _ (7837/2048) (isub (-196752051/250000000) (-7615901509/10000000000) (imul_py (-7743763383/10000000000) (-3871110083/5000000000) pt238.1 hd20.1 (by norm_num)) (imul_nx (-126318657/10000000000) (126318657/10000000000) pt238.2 hd20.2 (by norm_num)) (by norm_num))
  have hs20r : (-6481851037/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1234278749/2000000000) := sin_encl2 _ (7837/2048) (iadd (-6481851037/10000000000) (-1234278749/2000000000) (imul_py (-1265450571/2000000000) (-6325991927/10000000000) pt238.2 hd20.1 (by norm_num)) (imul_nx (-77299091/5000000000) (77299091/5000000000) pt238.1 hd20.2 (by norm_num)) (by norm_num))
  have hc20 : (-196752051/250000000) ≤ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((20:ℕ)):ℝ)) ≤ (-7615901509/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc20r; exact hc20r
  have hs20 : (-6481851037/10000000000) ≤ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((20:ℕ)):ℝ)) ≤ (-1234278749/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs20r; exact hs20r
  have hr20 : (-97841517/625000000) ≤ rr 20 σ t ∧ rr 20 σ t ≤ (-369964651/2500000000) := imul_px (-97841517/625000000) (-369964651/2500000000) hp20 hc20 (by norm_num)
  have hi20 : (-322331653/2500000000) ≤ ii 20 σ t ∧ ii 20 σ t ≤ (-299793469/2500000000) := imul_px (-322331653/2500000000) (-299793469/2500000000) hp20 hs20 (by norm_num)
  have hS20 : (-309219859/1250000000) ≤ SR 20 σ t ∧ SR 20 σ t ≤ (-919205931/10000000000) := SR_step 19 hS19 hr20 (by norm_num)
  have hI20 : (1258965623/5000000000) ≤ SI 20 σ t ∧ SI 20 σ t ≤ (4182967251/10000000000) := SI_step 19 hI19 hi20 (by norm_num)
  have hL21 := logb21
  have hp21 : (3174175/16777216) ≤ (((21:ℕ)):ℝ)^(-σ) ∧ (((21:ℕ)):ℝ)^(-σ) ≤ (406323/2097152) := rpow_mid 21 (by norm_num) rp218 rp219 h1 h2
  have hx21r : (691106593363003187/16384000000000000) ≤ t * Real.log (((21:ℕ)):ℝ) ∧ t * Real.log (((21:ℕ)):ℝ) ≤ (270220394613269177/6400000000000000) := imul_nn (691106593363003187/16384000000000000) (270220394613269177/6400000000000000) hT hL21 (by norm_num)
  have hx21 := ared 6 (4700433/1048576) (4742895/1048576) hx21r (by norm_num)
  have hd21 := dtrig _ (4611/1024) (21231/1048576) (by norm_num) hx21
  have hc21r : (-1138679809/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-470208747/2500000000) := cos_encl2 _ (4611/1024) (isub (-1138679809/5000000000) (-470208747/2500000000) (imul_py (-519827603/2500000000) (-1039442097/5000000000) pt239.1 hd21.1 (by norm_num)) (imul_nx (-99024603/5000000000) (99024603/5000000000) pt239.2 hd21.2 (by norm_num)) (by norm_num))
  have hs21r : (-9823535629/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-9737329123/10000000000) := sin_encl2 _ (4611/1024) (iadd (-9823535629/10000000000) (-9737329123/10000000000) (imul_py (-78251479/80000000) (-9779429877/10000000000) pt239.2 hd21.1 (by norm_num)) (imul_nx (-21050377/5000000000) (21050377/5000000000) pt239.1 hd21.2 (by norm_num)) (by norm_num))
  have hc21 : (-1138679809/5000000000) ≤ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((21:ℕ)):ℝ)) ≤ (-470208747/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc21r; exact hc21r
  have hs21 : (-9823535629/10000000000) ≤ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((21:ℕ)):ℝ)) ≤ (-9737329123/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs21r; exact hs21r
  have hr21 : (-441238209/10000000000) ≤ rr 21 σ t ∧ rr 21 σ t ≤ (-355845653/10000000000) := imul_px (-441238209/10000000000) (-355845653/10000000000) hp21 hc21 (by norm_num)
  have hi21 : (-475827273/2500000000) ≤ ii 21 σ t ∧ ii 21 σ t ≤ (-921129783/5000000000) := imul_px (-475827273/2500000000) (-921129783/5000000000) hp21 hs21 (by norm_num)
  have hS21 : (-2914997081/10000000000) ≤ SR 21 σ t ∧ SR 21 σ t ≤ (-19922681/156250000) := SR_step 20 hS20 hr21 (by norm_num)
  have hI21 : (307311077/5000000000) ≤ SI 21 σ t ∧ SI 21 σ t ≤ (468141537/2000000000) := SI_step 20 hI20 hi21 (by norm_num)
  have hL22 := logb22
  have hp22 : (3094441/16777216) ≤ (((22:ℕ)):ℝ)^(-σ) ∧ (((22:ℕ)):ℝ)^(-σ) ≤ (1585041/8388608) := rpow_mid 22 (by norm_num) rp249 rp250 h1 h2
  have hx22r : (701666636912123671/16384000000000000) ≤ t * Real.log (((22:ℕ)):ℝ) ∧ t * Real.log (((22:ℕ)):ℝ) ≤ (43895893880154183813/1024000000000000000) := imul_nn (701666636912123671/16384000000000000) (43895893880154183813/1024000000000000000) hT hL22 (by norm_num)
  have hx22 := ared 6 (1343997/262144) (1354755/262144) hx22r (by norm_num)
  have hd22 := dtrig _ (5271/1024) (5379/262144) (by norm_num) hx22
  have hc22r : (1611117/4000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (440083333/1000000000) := cos_encl2 _ (5271/1024) (isub (1611117/4000000) (440083333/1000000000) (imul_nn (4213869269/10000000000) (4214756561/10000000000) pt240.1 hd22.1 (by norm_num)) (imul_nx (-186076769/10000000000) (186076769/10000000000) pt240.2 hd22.2 (by norm_num)) (by norm_num))
  have hs22r : (-9154880837/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8980004413/10000000000) := sin_encl2 _ (5271/1024) (iadd (-9154880837/10000000000) (-8980004413/10000000000) (imul_py (-1813679433/2000000000) (-1813297617/2000000000) pt240.2 hd22.1 (by norm_num)) (imul_px (-10810459/1250000000) (10810459/1250000000) pt240.1 hd22.2 (by norm_num)) (by norm_num))
  have hc22 : (1611117/4000000) ≤ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((22:ℕ)):ℝ)) ≤ (440083333/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc22r; exact hc22r
  have hs22 : (-9154880837/10000000000) ≤ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((22:ℕ)):ℝ)) ≤ (-8980004413/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs22r; exact hs22r
  have hr22 : (742898359/10000000000) ≤ rr 22 σ t ∧ rr 22 σ t ≤ (16630891/200000000) := imul_nn (742898359/10000000000) (16630891/200000000) hp22 hc22 (by norm_num)
  have hi22 : (-108114343/625000000) ≤ ii 22 σ t ∧ ii 22 σ t ≤ (-828149731/5000000000) := imul_px (-108114343/625000000) (-828149731/5000000000) hp22 hs22 (by norm_num)
  have hS22 : (-1086049361/5000000000) ≤ SR 22 σ t ∧ SR 22 σ t ≤ (-221753517/5000000000) := SR_step 21 hS21 hr22 (by norm_num)
  have hI22 : (-557603667/5000000000) ≤ SI 22 σ t ∧ SI 22 σ t ≤ (684408223/10000000000) := SI_step 21 hI21 hi22 (by norm_num)
  have hL23 := logb23
  have hp23 : (3020123/16777216) ≤ (((23:ℕ)):ℝ)^(-σ) ∧ (((23:ℕ)):ℝ)^(-σ) ≤ (3095023/16777216) := rpow_mid 23 (by norm_num) rp251 rp252 h1 h2
  have hx23r : (355878593507851381/8192000000000000) ≤ t * Real.log (((23:ℕ)):ℝ) ∧ t * Real.log (((23:ℕ)):ℝ) ≤ (44527153360422597447/1024000000000000000) := imul_nn (355878593507851381/8192000000000000) (44527153360422597447/1024000000000000000) hT hL23 (by norm_num)
  have hx23 := ared 6 (3010933/524288) (3032715/524288) hx23r (by norm_num)
  have hd23 := dtrig _ (2951/512) (10891/524288) (by norm_num) hx23
  have hc23r : (1715121333/2000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (4391868643/5000000000) := cos_encl2 _ (2951/512) (isub (1715121333/2000000000) (4391868643/5000000000) (imul_nn (4339367761/5000000000) (8680608429/10000000000) pt243.1 hd23.1 (by norm_num)) (imul_nx (-103128857/10000000000) (103128857/10000000000) pt243.2 hd23.2 (by norm_num)) (by norm_num))
  have hs23r : (-40194531/78125000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-478318541/1000000000) := sin_encl2 _ (2951/512) (iadd (-40194531/78125000) (-478318541/1000000000) (imul_py (-2482289131/5000000000) (-1240876779/2500000000) pt243.2 hd23.1 (by norm_num)) (imul_px (-90160853/5000000000) (90160853/5000000000) pt243.1 hd23.2 (by norm_num)) (by norm_num))
  have hc23 : (1715121333/2000000000) ≤ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((23:ℕ)):ℝ)) ≤ (4391868643/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc23r; exact hc23r
  have hs23 : (-40194531/78125000) ≤ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((23:ℕ)):ℝ)) ≤ (-478318541/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs23r; exact hs23r
  have hr23 : (1543723757/10000000000) ≤ rr 23 σ t ∧ rr 23 σ t ≤ (1620404061/10000000000) := imul_nn (1543723757/10000000000) (1620404061/10000000000) hp23 hc23 (by norm_num)
  have hi23 : (-14829993/156250000) ≤ ii 23 σ t ∧ ii 23 σ t ≤ (-86103727/1000000000) := imul_px (-14829993/156250000) (-86103727/1000000000) hp23 hs23 (by norm_num)
  have hS23 : (-125674993/2000000000) ≤ SR 23 σ t ∧ SR 23 σ t ≤ (1176897027/10000000000) := SR_step 22 hS22 hr23 (by norm_num)
  have hI23 : (-1032163443/5000000000) ≤ SI 23 σ t ∧ SI 23 σ t ≤ (-176629047/10000000000) := SI_step 22 hI22 hi23 (by norm_num)
  have hL24 := logb24
  have hp24 : (1475321/8388608) ≤ (((24:ℕ)):ℝ)^(-σ) ∧ (((24:ℕ)):ℝ)^(-σ) ≤ (378103/2097152) := rpow_mid 24 (by norm_num) rp253 rp254 h1 h2
  have hx24r : (721418219488769227/16384000000000000) ≤ t * Real.log (((24:ℕ)):ℝ) ∧ t * Real.log (((24:ℕ)):ℝ) ≤ (45131542444783919443/1024000000000000000) := imul_nn (721418219488769227/16384000000000000) (45131542444783919443/1024000000000000000) hT hL24 (by norm_num)
  have hx24 := ared 7 (6441/131072) (11991/131072) hx24r (by norm_num)
  have hd24 := dtrig _ (9/128) (2775/131072) (by norm_num) hx24
  have hc24r : (4979090653/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (9990164943/10000000000) := cos_encl2 _ (9/128) (isub (4979090653/5000000000) (9990164943/10000000000) (imul_nn (1246631913/1250000000) (1995058189/2000000000) pt246.1 hd24.1 (by norm_num)) (imul_px (-7436999/5000000000) (7436999/5000000000) pt246.2 hd24.2 (by norm_num)) (by norm_num))
  have hs24r : (122798941/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ) - ((7:ℕ):ℝ) * (2 * Real.pi)) ≤ (228434589/2500000000) := sin_encl2 _ (9/128) (iadd (122798941/2500000000) (228434589/2500000000) (imul_nn (702388333/10000000000) (702545787/10000000000) pt246.2 hd24.1 (by norm_num)) (imul_px (-211192569/10000000000) (211192569/10000000000) pt246.1 hd24.2 (by norm_num)) (by norm_num))
  have hc24 : (4979090653/5000000000) ≤ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((24:ℕ)):ℝ)) ≤ (9990164943/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc24r; exact hc24r
  have hs24 : (122798941/2500000000) ≤ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((24:ℕ)):ℝ)) ≤ (228434589/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs24r; exact hs24r
  have hr24 : (875682473/5000000000) ≤ rr 24 σ t ∧ rr 24 σ t ≤ (1801162403/10000000000) := imul_nn (875682473/5000000000) (1801162403/10000000000) hp24 hc24 (by norm_num)
  have hi24 : (17277513/2000000000) ≤ ii 24 σ t ∧ ii 24 σ t ≤ (82370571/5000000000) := imul_nn (17277513/2000000000) (82370571/5000000000) hp24 hs24 (by norm_num)
  have hS24 : (1122989981/10000000000) ≤ SR 24 σ t ∧ SR 24 σ t ≤ (297805943/1000000000) := SR_step 23 hS23 hr24 (by norm_num)
  have hI24 : (-1977939321/10000000000) ≤ SI 24 σ t ∧ SI 24 σ t ≤ (-2377581/2000000000) := SI_step 23 hI23 hi24 (by norm_num)
  have e1 := imul_py (-1372699269/10000000000) (-101770967/2000000000) hM hS24 (by norm_num)
  have e2 := imul_px (-2743038701/1000000000) (-164706691/10000000000) hT hI24 (by norm_num)
  have e3 := icmul (2627047419/625000000) (5403487209/1250000000) (((24:ℕ)):ℝ) (by positivity) hr24 (by norm_num)
  have hPR : (529186897/400000000) ≤ PRe 24 σ t ∧ PRe 24 σ t ≤ (21277168073/5000000000) := iadd (529186897/400000000) (21277168073/5000000000) (iadd (-28803086279/10000000000) (-336780763/5000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_nn (15559004253/10000000000) (10325054191/2500000000) hT hS24 (by norm_num)
  have f2 := imul_nx (2693353/5000000000) (455853203/5000000000) hM hI24 (by norm_num)
  have f3 := icmul (51832539/250000000) (247111713/625000000) (((24:ℕ)):ℝ) (by positivity) hi24 (by norm_num)
  have hPI : (10693510439/10000000000) ≤ PIm 24 σ t ∧ PIm 24 σ t ≤ (19610764249/5000000000) := isub (10693510439/10000000000) (19610764249/5000000000) (isub (14647297847/10000000000) (20647415029/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (69/128) ≤ σ ∧ σ ≤ (35/64) := ⟨h1, h2⟩
  have h2s : (5/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (3/32) := ⟨by linarith, by linarith⟩
  have u1 := imul_py (-12972239/156250000) (-793587241/10000000000) hM hr24 (by norm_num)
  have u2 := imul_nn (47875921/400000000) (1142328593/5000000000) hT hi24 (by norm_num)
  have hY := iadd (366674729/10000000000) (298213989/2000000000) u1 u2 (by norm_num)
  have v1 := imul_nn (303314089/125000000) (24978815709/10000000000) hT hr24 (by norm_num)
  have v2 := imul_py (-75935371/10000000000) (-7828873/2000000000) hM hi24 (by norm_num)
  have hYI := isub (4860854297/2000000000) (626368777/250000000) v1 v2 (by norm_num)
  have hm := imul_py (-1260375977/5000000000) (-2442626953/10000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-1925780496599/10000000000) (-1922047464847/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (10824203491/10000000000) (13001403809/10000000000) hT h2s (by norm_num)
  have g1 := imul_py (-346864342691/10000000000) (-42077581931/1250000000) hw hr24 (by norm_num)
  have g2 := imul_nn (46753829/5000000000) (53546653/2500000000) hwi hi24 (by norm_num)
  have hZ := iadd (-346770835033/10000000000) (-84101617209/2500000000) g1 g2 (by norm_num)
  have g3 := imul_nn (59241033/312500000) (2341763973/10000000000) hwi hr24 (by norm_num)
  have g4 := imul_py (-15862763913/5000000000) (-1660410003/1000000000) hw hi24 (by norm_num)
  have hZI := isub (9249906543/5000000000) (34067291799/10000000000) g3 g4 (by norm_num)
  have hPR2 : (2820018013/2500000000) ≤ PRe2 24 σ t ∧ PRe2 24 σ t ≤ (20601460383/5000000000) := PRe2_encl 24 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (-1769629639/10000000000) ≤ PIm2 24 σ t ∧ PIm2 24 σ t ≤ (6796920491/2500000000) := PIm2_encl 24 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (2820018013/2500000000)^2 ≤ PRe2 24 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (0)^2 ≤ PIm2 24 σ t ^ 2 := sq_lo_zero
  exact crit2_of_bounds 24 σ t (69/128) (35/64) (14201/1024) (378103/2097152) (2820018013/2500000000) (0) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp24.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile8 (σ t : ℝ) (h1 : (35/64) ≤ σ) (h2 : σ ≤ (71/128)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-29/64) ≤ σ - 1 ∧ σ - 1 ≤ (-57/128) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (5711001/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11484027/16777216) := rpow_mid 2 (by norm_num) rp255 rp256 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt120.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt120.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt120.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt120.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-6746850861/10000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-3349616849/5000000000) := imul_px (-6746850861/10000000000) (-3349616849/5000000000) hp2 hc2 (by norm_num)
  have hi2 : (-1218919439/10000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-574637849/5000000000) := imul_px (-1218919439/10000000000) (-574637849/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (3253149139/10000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1650383151/5000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-1218919439/10000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-574637849/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9121507/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4600069/8388608) := rpow_mid 3 (by norm_num) rp257 rp258 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt123.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt123.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt123.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt123.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-969411843/2000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-4767218143/10000000000) := imul_px (-969411843/2000000000) (-4767218143/10000000000) hp3 hc3 (by norm_num)
  have hi3 : (1271456903/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2636583081/10000000000) := imul_nn (1271456903/5000000000) (2636583081/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-398477519/2500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1466451841/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (1323994367/10000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1487307383/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (3888075/8388608) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7860831/16777216) := rpow_mid 4 (by norm_num) rp259 rp260 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt126.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt126.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt126.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt126.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (4341851861/10000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (110483279/250000000) := imul_nn (4341851861/10000000000) (110483279/250000000) hp4 hc4 (by norm_num)
  have hi4 : (1540272219/10000000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (819893077/5000000000) := imul_nn (1540272219/10000000000) (819893077/5000000000) hp4 hs4 (by norm_num)
  have hS4 : (549588357/2000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (2952879319/10000000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (1432133293/5000000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (3127093537/10000000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (858855/2097152) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (3478891/8388608) := rpow_mid 5 (by norm_num) rp261 rp262 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt129.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt129.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt129.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt129.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-124334981/312500000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-1951566277/5000000000) := imul_px (-124334981/312500000) (-1951566277/5000000000) hp5 hc5 (by norm_num)
  have hi5 : (-313915967/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-289018621/2500000000) := imul_px (-313915967/2500000000) (-289018621/2500000000) hp5 hs5 (by norm_num)
  have hS5 : (-1230777607/10000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-190050647/2000000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (804301359/5000000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (1971019053/10000000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (3104981/8388608) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (3148753/8388608) := rpow_mid 6 (by norm_num) rp263 rp264 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt132.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt132.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt132.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt132.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3499699453/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3577282111/10000000000) := imul_nn (3499699453/10000000000) (3577282111/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-12223361/100000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-280475819/2500000000) := imul_px (-12223361/100000000) (-280475819/2500000000) hp6 hs6 (by norm_num)
  have hS6 : (1134460923/5000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (656757219/2500000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (193133309/5000000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (849115777/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (1425261/4194304) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5788381/16777216) := rpow_mid 7 (by norm_num) rp265 rp266 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt135.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt135.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt135.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt135.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-877078401/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-389452469/5000000000) := imul_px (-877078401/10000000000) (-389452469/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (205404377/625000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (839640243/2500000000) := imul_nn (205404377/625000000) (839640243/2500000000) hp7 hs7 (by norm_num)
  have hS7 : (278368689/2000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (924061969/5000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (73454733/200000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (4207676749/10000000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5294037/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (5380749/16777216) := rpow_mid 8 (by norm_num) rp267 rp268 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt138.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt138.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt138.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt138.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-2801428599/10000000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-542497403/2000000000) := imul_px (-2801428599/10000000000) (-542497403/2000000000) hp8 hc8 (by norm_num)
  have hi8 : (-409717823/2500000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-30734177/200000000) := imul_px (-409717823/2500000000) (-30734177/200000000) hp8 hs8 (by norm_num)
  have hS8 : (-704792577/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-864363077/10000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (1016932679/5000000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (2670967899/10000000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (4959219/16777216) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (157659/524288) := rpow_mid 9 (by norm_num) rp269 rp270 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt141.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt141.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt141.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt141.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (1591134821/10000000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (1692254209/10000000000) := imul_nn (1591134821/10000000000) (1692254209/10000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2534543057/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-2443562859/10000000000) := imul_px (-2534543057/10000000000) (-2443562859/10000000000) hp9 hs9 (by norm_num)
  have hS9 : (181549667/10000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (206972783/2500000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-500677699/10000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (2842563/125000000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (2338849/8388608) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4762611/16777216) := rpow_mid 10 (by norm_num) rp271 rp272 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt144.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt144.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt144.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt144.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (2464764577/10000000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (2548990209/10000000000) := imul_nn (2464764577/10000000000) (2548990209/10000000000) hp10 hc10 (by norm_num)
  have hi10 : (1227741001/10000000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (663551251/5000000000) := imul_nn (1227741001/10000000000) (663551251/5000000000) hp10 hs10 (by norm_num)
  have hS10 : (661578561/2500000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3376881341/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (363531651/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (777253771/5000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (4436823/16777216) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (4520729/16777216) := rpow_mid 11 (by norm_num) rp273 rp274 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt147.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt147.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt147.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt147.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-39394099/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-21467671/400000000) := imul_px (-39394099/625000000) (-21467671/400000000) hp11 hc11 (by norm_num)
  have hi11 : (51424017/200000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (2638823013/10000000000) := imul_nn (51424017/200000000) (2638823013/10000000000) hp11 hs11 (by norm_num)
  have hS11 : (100800433/500000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (1420094783/5000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (412283019/1250000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (838666111/2000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (4227769/16777216) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (4310651/16777216) := rpow_mid 12 (by norm_num) rp275 rp276 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt150.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt150.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt150.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt150.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-1274163989/5000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-497394467/2000000000) := imul_px (-1274163989/5000000000) (-497394467/2000000000) hp12 hc12 (by norm_num)
  have hi12 : (324290437/10000000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (414341153/10000000000) := imul_nn (324290437/10000000000) (414341153/10000000000) hp12 hs12 (by norm_num)
  have hS12 : (-266159659/5000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (353217231/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (3622554589/10000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (1151917927/2500000000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (505521/2097152) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (2063015/8388608) := rpow_mid 13 (by norm_num) rp277 rp278 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (18177796096323265113/512000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (540201/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4203/1024) (2217/131072) (by norm_num) hx13
  have hc13r : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348235267/625000000) := cos_encl2 _ (4203/1024) (isub (-1170052963/2000000000) (-348235267/625000000) (imul_py (-713927881/1250000000) (-5710606039/10000000000) pt153.1 hd13.1 (by norm_num)) (imul_nx (-138841767/10000000000) (138841767/10000000000) pt153.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8110731309/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8305115741/10000000000) (-8110731309/10000000000) (imul_py (-8208510631/10000000000) (-8207336419/10000000000) pt153.2 hd13.1 (by norm_num)) (imul_nx (-9660511/1000000000) (9660511/1000000000) pt153.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-348235267/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8110731309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1438758859/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-1343080447/10000000000) := imul_px (-1438758859/10000000000) (-1343080447/10000000000) hp13 hc13 (by norm_num)
  have hi13 : (-2042481703/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1955101491/10000000000) := imul_px (-2042481703/10000000000) (-1955101491/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-1971078177/10000000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-61866451/625000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (790036443/5000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (2652570217/10000000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (242581/1048576) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (1981077/8388608) := rpow_mid 14 (by norm_num) rp279 rp280 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (74883251727858313/2048000000000000) := imul_nn (233787491187208573/6400000000000000) (74883251727858313/2048000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670219/131072) (674805/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (2293/131072) (by norm_num) hx14
  have hc14r : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4223479657/10000000000) := cos_encl2 _ (2627/512) (isub (487895591/1250000000) (4223479657/10000000000) (imul_nn (1015752819/2500000000) (4063633109/10000000000) pt156.1 hd14.1 (by norm_num)) (imul_nx (-39961637/2500000000) (39961637/2500000000) pt156.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-566539227/625000000) := sin_encl2 _ (2627/512) (iadd (-9208205863/10000000000) (-566539227/625000000) (imul_py (-1827423169/2000000000) (-182714353/200000000) pt156.2 hd14.1 (by norm_num)) (imul_px (-35545009/5000000000) (35545009/5000000000) pt156.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4223479657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-566539227/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (112871361/1250000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (199485741/2000000000) := imul_nn (112871361/1250000000) (199485741/2000000000) hp14 hc14 (by norm_num)
  have hi14 : (-271829439/1250000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-2097040591/10000000000) := imul_px (-271829439/1250000000) (-2097040591/10000000000) hp14 hs14 (by norm_num)
  have hS14 : (-1068107289/10000000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (7565489/10000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-297281313/5000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (277764813/5000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3735567/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (1907723/8388608) := rpow_mid 15 (by norm_num) rp281 rp282 h1 h2
  have hx15r : (19191951775204707577/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2401278889259393/64000000000000) := imul_nn (19191951775204707577/512000000000000000) (2401278889259393/64000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6363127/1048576) (6401033/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (18953/1048576) (by norm_num) hx15
  have hc15r : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2460596843/2500000000) := cos_encl2 _ (12465/2048) (isub (9770114897/10000000000) (2460596843/2500000000) (imul_nn (980545013/1000000000) (9807052139/10000000000) pt159.1 hd15.1 (by norm_num)) (imul_nx (-35335233/10000000000) (35335233/10000000000) pt159.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-222167803/1250000000) := sin_encl2 _ (12465/2048) (iadd (-2132186493/10000000000) (-222167803/1250000000) (imul_py (-195492413/1000000000) (-1954604787/10000000000) pt159.2 hd15.1 (by norm_num)) (imul_px (-177262363/10000000000) (177262363/10000000000) pt159.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2460596843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-222167803/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (54384647/250000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2238339039/10000000000) := imul_nn (54384647/250000000) (2238339039/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-96979647/2000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-98934497/2500000000) := imul_px (-96979647/2000000000) (-98934497/2500000000) hp15 hs15 (by norm_num)
  have hS15 : (1107278591/10000000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (140369033/625000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-1079460861/10000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (79895819/5000000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3604203/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (1841565/8388608) := rpow_mid 16 (by norm_num) rp283 rp284 h1 h2
  have hx16r : (9824668137253336627/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (157344409987158363/4096000000000000) := imul_nn (9824668137253336627/256000000000000000) (157344409987158363/4096000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (177863/262144) (187449/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1427/2048) (4793/262144) (by norm_num) hx16
  have hc16r : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311459181/400000000) := cos_encl2 _ (1427/2048) (isub (3775262333/5000000000) (311459181/400000000) (imul_nn (1916965287/2500000000) (7669143043/10000000000) pt162.1 hd16.1 (by norm_num)) (imul_px (-58668241/5000000000) (58668241/5000000000) pt162.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6557716643/10000000000) := sin_encl2 _ (1427/2048) (iadd (6276201131/10000000000) (6557716643/10000000000) (imul_nn (3208211273/5000000000) (1604373807/2500000000) pt162.2 hd16.1 (by norm_num)) (imul_px (-28044283/2000000000) (28044283/2000000000) pt162.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (311459181/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6557716643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (162205837/1000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (85468937/500000000) := imul_nn (162205837/1000000000) (85468937/500000000) hp16 hc16 (by norm_num)
  have hi16 : (1348298963/10000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (143962639/1000000000) := imul_nn (1348298963/10000000000) (143962639/1000000000) hp16 hs16 (by norm_num)
  have hS16 : (2729336961/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (988820817/2500000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (134419051/5000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (399854507/2500000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (3485017/16777216) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1781511/8388608) := rpow_mid 17 (by norm_num) rp285 rp286 h1 h2
  have hx17r : (5019745742329935253/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (643139429100964197/16384000000000000) := imul_nn (5019745742329935253/128000000000000000) (643139429100964197/16384000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (397739/262144) (407637/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1573/1024) (4949/262144) (by norm_num) hx17
  have hc17r : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (53524169/1000000000) := cos_encl2 _ (1573/1024) (isub (15782801/1000000000) (53524169/1000000000) (imul_nn (346503969/10000000000) (346565731/10000000000) pt165.1 hd17.1 (by norm_num)) (imul_px (-188675959/10000000000) (188675959/10000000000) pt165.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000535599/10000000000) := sin_encl2 _ (1573/1024) (iadd (9985669011/10000000000) (10000535599/10000000000) (imul_nn (2498052951/2500000000) (4996996403/5000000000) pt165.2 hd17.1 (by norm_num)) (imul_px (-6542793/10000000000) (6542793/10000000000) pt165.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (53524169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (10000535599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (32784539/10000000000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (56835351/5000000000) := imul_nn (32784539/10000000000) (56835351/5000000000) hp17 hc17 (by norm_num)
  have hi17 : (518563781/2500000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (2123840353/10000000000) := imul_nn (518563781/2500000000) (2123840353/10000000000) hp17 hs17 (by norm_num)
  have hS17 : (5524243/20000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (406895397/1000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (1171546613/5000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3723258381/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (1688129/8388608) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (1726685/8388608) := rpow_mid 18 (by norm_num) rp287 rp288 h1 h2
  have hx18r : (2560508081025431561/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (32805719452131631/819200000000000) := imul_nn (2560508081025431561/64000000000000000) (32805719452131631/819200000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (151311/65536) (153841/65536) hx18r (by norm_num)
  have hd18 := dtrig _ (149/64) (1265/65536) (by norm_num) hx18
  have hc18r : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53826257/80000000) := cos_encl2 _ (149/64) (isub (-7010092399/10000000000) (-53826257/80000000) (imul_py (-1373965431/2000000000) (-6868547369/10000000000) pt168.1 hd18.1 (by norm_num)) (imul_px (-35066311/2500000000) (35066311/2500000000) pt168.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (14798683/20000000) := sin_encl2 _ (149/64) (iadd (7132779907/10000000000) (14798683/20000000) (imul_nn (45408649/62500000) (7266737567/10000000000) pt168.2 hd18.1 (by norm_num)) (imul_nx (-132603933/10000000000) (132603933/10000000000) pt168.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-53826257/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (14798683/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-1442935633/10000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1354003927/10000000000) := imul_px (-1442935633/10000000000) (-1354003927/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (1435405327/10000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (1523057459/10000000000) := imul_nn (1435405327/10000000000) (1523057459/10000000000) hp18 hs18 (by norm_num)
  have hS18 : (1319185867/10000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2714950043/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3778498553/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (16394737/31250000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (1638253/8388608) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3352755/16777216) := rpow_mid 19 (by norm_num) rp289 rp290 h1 h2
  have hx19r : (20867239045345891413/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (83548456033873159/2048000000000000) := imul_nn (20867239045345891413/512000000000000000) (83548456033873159/2048000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3205717/1048576) (3246507/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (6301/2048) (20395/1048576) (by norm_num) hx19
  have hc19r : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2491104519/2500000000) := cos_encl2 _ (6301/2048) (isub (-1951474/1953125) (-2491104519/2500000000) (imul_py (-498946313/500000000) (-1247129837/1250000000) pt171.1 hd19.1 (by norm_num)) (imul_px (-631031/500000000) (631031/500000000) pt171.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (33718431/400000000) := sin_encl2 _ (6301/2048) (iadd (454654059/10000000000) (33718431/400000000) (imul_nn (10136657/156250000) (324434393/5000000000) pt171.2 hd19.1 (by norm_num)) (imul_nx (-194091989/10000000000) (194091989/10000000000) pt171.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2491104519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (33718431/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1996708439/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-1946000791/10000000000) := imul_px (-1996708439/10000000000) (-1946000791/10000000000) hp19 hc19 (by norm_num)
  have hi19 : (88791653/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (168457089/10000000000) := imul_nn (88791653/10000000000) (168457089/10000000000) hp19 hs19 (by norm_num)
  have hS19 : (-169380643/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (192237313/2500000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1933645103/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5414772929/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-34843013/1000000000) (19187651/625000000) hM hS19 (by norm_num)
  have e2 := imul_nn (3345640343/625000000) (3000862927/400000000) hT hI19 (by norm_num)
  have e3 := icmul (-37937460341/10000000000) (-36974015029/10000000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (15244355017/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (19177280281/5000000000) := iadd (15244355017/10000000000) (19177280281/5000000000) (iadd (26590907679/5000000000) (75328575591/10000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-9387062003/10000000000) (2663444217/2500000000) hT hS19 (by norm_num)
  have f2 := imul_py (-306696123/1250000000) (-1722152669/10000000000) hM hI19 (by norm_num)
  have f3 := icmul (1687041407/10000000000) (3200684691/10000000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-434623761/400000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (2284060889/2000000000) := isub (-434623761/400000000) (2284060889/2000000000) (isub (-3832454667/5000000000) (3276836463/2500000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (35/64) ≤ σ ∧ σ ≤ (71/128) := ⟨h1, h2⟩
  have h2s : (3/32) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (7/64) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (866578477/10000000000) (56547407/625000000) hM hr19 (by norm_num)
  have u2 := imul_nn (49161441/400000000) (1166984839/5000000000) hT hi19 (by norm_num)
  have hY := iadd (1047807251/5000000000) (323872819/1000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-1106574257/400000000) (-26936147667/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-76332119/10000000000) (-617813/156250000) hM hi19 (by norm_num)
  have hYI := isub (-27624816393/10000000000) (-6714953887/2500000000) v1 v2 (by norm_num)
  have hm := imul_py (-502685547/2000000000) (-1217651367/5000000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-192211826563/1000000000) (-1918388710021/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (1297668457/1000000000) (1894235611/1250000000) hT h2s (by norm_num)
  have g1 := imul_nx (186659297357/5000000000) (191895488087/5000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (115222127/10000000000) (127638967/5000000000) hwi hi19 (by norm_num)
  have hZ := iadd (373433816841/10000000000) (96011563527/2500000000) g1 g2 (by norm_num)
  have g3 := imul_px (-378223623/1250000000) (-2525263843/10000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-1295177791/400000000) (-3406738093/2000000000) hw hi19 (by norm_num)
  have hZI := isub (14007901481/10000000000) (7463545233/2500000000) g3 g4 (by norm_num)
  have hPR2 : (15262858539/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (38991166707/10000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (2625751913/10000000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (25363652033/10000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15262858539/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (2625751913/10000000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (35/64) (71/128) (28375/2048) (3352755/16777216) (15262858539/10000000000) (2625751913/10000000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem tile9 (σ t : ℝ) (h1 : (71/128) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (7087/512) ≤ t) (h4 : t ≤ (28375/2048)) : riemannZeta ((σ:ℂ) + (t:ℂ) * Complex.I) ≠ 0 := by
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (7087/512) ≤ t ∧ t ≤ (28375/2048) := ⟨h3, h4⟩
  have hM : (-57/128) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11422007/16777216) := rpow_mid 2 (by norm_num) rp291 rp292 h1 h2
  have hx2r : (2456167034310866109/256000000000000000) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (78672204993654659/8192000000000000) := imul_nn (2456167034310866109/256000000000000000) (78672204993654659/8192000000000000) hT hL2 (by norm_num)
  have hx2 := ared 1 (1736031/524288) (1740961/524288) hx2r (by norm_num)
  have hd2 := dtrig _ (6791/2048) (2465/524288) (by norm_num) hx2
  have hc2r : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4920087161/5000000000) := cos_encl2 _ (6791/2048) (isub (-2464148121/2500000000) (-4920087161/5000000000) (imul_py (-9848437829/10000000000) (-9848328977/10000000000) pt120.1 hd2.1 (by norm_num)) (imul_nx (-1630931/2000000000) (1630931/2000000000) pt120.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2r : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ) - ((1:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1688114451/10000000000) := sin_encl2 _ (6791/2048) (iadd (-1780740737/10000000000) (-1688114451/10000000000) (imul_py (-86721859/500000000) (-216802251/1250000000) pt120.2 hd2.1 (by norm_num)) (imul_nx (-46303557/10000000000) (46303557/10000000000) pt120.1 hd2.2 (by norm_num)) (by norm_num))
  have hc2 : (-2464148121/2500000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (-4920087161/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc2r; exact hc2r
  have hs2 : (-1780740737/10000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (-1688114451/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs2r; exact hs2r
  have hr2 : (-419400887/625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (-6663053619/10000000000) := imul_px (-419400887/625000000) (-6663053619/10000000000) hp2 hc2 (by norm_num)
  have hi2 : (-121233661/1000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (-571534443/5000000000) := imul_px (-121233661/1000000000) (-571534443/5000000000) hp2 hs2 (by norm_num)
  have hS2 : (205599113/625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (3336946381/10000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (-121233661/1000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (-571534443/5000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (1140189/2097152) := rpow_mid 3 (by norm_num) rp293 rp294 h1 h2
  have hx3r : (3892932644892145243/256000000000000000) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (249384989527862773/16384000000000000) := imul_nn (3892932644892145243/256000000000000000) (249384989527862773/16384000000000000) hT hL3 (by norm_num)
  have hx3 := ared 2 (346035/131072) (347981/131072) hx3r (by norm_num)
  have hd3 := dtrig _ (2711/1024) (973/131072) (by norm_num) hx3
  have hc3r : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (-548022441/625000000) := cos_encl2 _ (2711/1024) (isub (-8839015177/10000000000) (-548022441/625000000) (imul_py (-1760761681/2000000000) (-2200891457/2500000000) pt123.1 hd3.1 (by norm_num)) (imul_px (-8801693/2500000000) (8801693/2500000000) pt123.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3r : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ) - ((2:ℕ):ℝ) * (2 * Real.pi)) ≤ (4808028297/10000000000) := sin_encl2 _ (2711/1024) (iadd (4677189219/10000000000) (4808028297/10000000000) (imul_nn (4742543419/10000000000) (4742674097/10000000000) pt123.2 hd3.1 (by norm_num)) (imul_nx (-326771/50000000) (326771/50000000) pt123.1 hd3.2 (by norm_num)) (by norm_num))
  have hc3 : (-8839015177/10000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (-548022441/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc3r; exact hc3r
  have hs3 : (4677189219/10000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (4808028297/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs3r; exact hs3r
  have hr3 : (-4805635393/10000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (-236323833/500000000) := imul_px (-4805635393/10000000000) (-236323833/500000000) hp3 hc3 (by norm_num)
  have hi3 : (1260590809/5000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (2614050377/10000000000) := imul_nn (1260590809/5000000000) (2614050377/10000000000) hp3 hs3 (by norm_num)
  have hS3 : (-303209917/2000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (-1389530279/10000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (81802813/625000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (1470981491/10000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have hL4 := logb4
  have hp4 : (7692385/16777216) ≤ (((4:ℕ)):ℝ)^(-σ) ∧ (((4:ℕ)):ℝ)^(-σ) ≤ (7776155/16777216) := rpow_mid 4 (by norm_num) rp295 rp296 h1 h2
  have hx4r : (4912334068625027673/256000000000000000) ≤ t * Real.log (((4:ℕ)):ℝ) ∧ t * Real.log (((4:ℕ)):ℝ) ≤ (15734440998720853/819200000000000) := imul_nn (4912334068625027673/256000000000000000) (15734440998720853/819200000000000) hT hL4 (by norm_num)
  have hx4 := ared 3 (355215/1048576) (374897/1048576) hx4r (by norm_num)
  have hd4 := dtrig _ (713/2048) (9841/1048576) (by norm_num) hx4
  have hc4r : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (1886418203/2000000000) := cos_encl2 _ (713/2048) (isub (9367641637/10000000000) (1886418203/2000000000) (imul_nn (1879931867/2000000000) (9400073317/10000000000) pt126.1 hd4.1 (by norm_num)) (imul_px (-16008849/5000000000) (16008849/5000000000) pt126.2 hd4.2 (by norm_num)) (by norm_num))
  have hs4r : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (437470391/1250000000) := sin_encl2 _ (713/2048) (iadd (25962277/78125000) (437470391/1250000000) (imul_nn (3411392169/10000000000) (682308483/2000000000) pt126.2 hd4.1 (by norm_num)) (imul_px (-88220713/10000000000) (88220713/10000000000) pt126.1 hd4.2 (by norm_num)) (by norm_num))
  have hc4 : (9367641637/10000000000) ≤ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((4:ℕ)):ℝ)) ≤ (1886418203/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc4r; exact hc4r
  have hs4 : (25962277/78125000) ≤ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((4:ℕ)):ℝ)) ≤ (437470391/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs4r; exact hs4r
  have hr4 : (2147540629/5000000000) ≤ rr 4 σ t ∧ rr 4 σ t ≤ (874345323/2000000000) := imul_nn (2147540629/5000000000) (874345323/2000000000) hp4 hc4 (by norm_num)
  have hi4 : (190460043/1250000000) ≤ ii 4 σ t ∧ ii 4 σ t ≤ (1622122559/10000000000) := imul_nn (190460043/1250000000) (1622122559/10000000000) hp4 hs4 (by norm_num)
  have hS4 : (2779031673/10000000000) ≤ SR 4 σ t ∧ SR 4 σ t ≤ (186387271/625000000) := SR_step 3 hS3 hr4 (by norm_num)
  have hI4 : (354065669/1250000000) ≤ SI 4 σ t ∧ SI 4 σ t ≤ (61862081/200000000) := SI_step 3 hI3 hi4 (by norm_num)
  have hL5 := logb5
  have hp5 : (1696247/4194304) ≤ (((5:ℕ)):ℝ)^(-σ) ∧ (((5:ℕ)):ℝ)^(-σ) ≤ (6870845/16777216) := rpow_mid 5 (by norm_num) rp297 rp298 h1 h2
  have hx5r : (11406086485413854529/512000000000000000) ≤ t * Real.log (((5:ℕ)):ℝ) ∧ t * Real.log (((5:ℕ)):ℝ) ≤ (36534240612274273/1638400000000000) := imul_nn (11406086485413854529/512000000000000000) (36534240612274273/1638400000000000) hT hL5 (by norm_num)
  have hx5 := ared 3 (3594281/1048576) (3616727/1048576) hx5r (by norm_num)
  have hd5 := dtrig _ (3521/1024) (11223/1048576) (by norm_num) hx5
  have hc5r : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-238266711/250000000) := cos_encl2 _ (3521/1024) (isub (-1199229773/1250000000) (-238266711/250000000) (imul_py (-4781263587/5000000000) (-191239589/200000000) pt129.1 hd5.1 (by norm_num)) (imul_nx (-3131101/1000000000) (3131101/1000000000) pt129.2 hd5.2 (by norm_num)) (by norm_num))
  have hs5r : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-282290249/1000000000) := sin_encl2 _ (3521/1024) (iadd (-756941793/2500000000) (-282290249/1000000000) (imul_py (-2925418613/10000000000) (-2925251049/10000000000) pt129.2 hd5.1 (by norm_num)) (imul_nx (-102348559/10000000000) (102348559/10000000000) pt129.1 hd5.2 (by norm_num)) (by norm_num))
  have hc5 : (-1199229773/1250000000) ≤ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((5:ℕ)):ℝ)) ≤ (-238266711/250000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc5r; exact hc5r
  have hs5 : (-756941793/2500000000) ≤ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((5:ℕ)):ℝ)) ≤ (-282290249/1000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs5r; exact hs5r
  have hr5 : (-3929005571/10000000000) ≤ rr 5 σ t ∧ rr 5 σ t ≤ (-963590607/2500000000) := imul_px (-3929005571/10000000000) (-963590607/2500000000) hp5 hc5 (by norm_num)
  have hi5 : (-309993609/2500000000) ≤ ii 5 σ t ∧ ii 5 σ t ≤ (-114162919/1000000000) := imul_px (-309993609/2500000000) (-114162919/1000000000) hp5 hs5 (by norm_num)
  have hS5 : (-574986949/5000000000) ≤ SR 5 σ t ∧ SR 5 σ t ≤ (-218041523/2500000000) := SR_step 4 hS4 hr5 (by norm_num)
  have hI5 : (398137729/2500000000) ≤ SI 5 σ t ∧ SI 5 σ t ≤ (97573743/500000000) := SI_step 4 hI4 hi5 (by norm_num)
  have hL6 := logb6
  have hp6 : (765455/2097152) ≤ (((6:ℕ)):ℝ)^(-σ) ∧ (((6:ℕ)):ℝ)^(-σ) ≤ (6209967/16777216) := rpow_mid 6 (by norm_num) rp299 rp300 h1 h2
  have hx6r : (12698199358412606527/512000000000000000) ≤ t * Real.log (((6:ℕ)):ℝ) ∧ t * Real.log (((6:ℕ)):ℝ) ≤ (81345879902994103/3276800000000000) := imul_nn (12698199358412606527/512000000000000000) (81345879902994103/3276800000000000) hT hL6 (by norm_num)
  have hx6 := ared 3 (3120309/524288) (3132747/524288) hx6r (by norm_num)
  have hd6 := dtrig _ (12213/2048) (6219/524288) (by norm_num) hx6
  have hc6r : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (4765127231/5000000000) := cos_encl2 _ (12213/2048) (isub (4727501849/5000000000) (4765127231/5000000000) (imul_nn (9492295159/10000000000) (9492963001/10000000000) pt132.1 hd6.1 (by norm_num)) (imul_nx (-37291461/10000000000) (37291461/10000000000) pt132.2 hd6.2 (by norm_num)) (by norm_num))
  have hs6r : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ) - ((3:ℕ):ℝ) * (2 * Real.pi)) ≤ (-189437689/625000000) := sin_encl2 _ (12213/2048) (iadd (-3256431477/10000000000) (-189437689/625000000) (imul_py (-3143827837/10000000000) (-392950833/1250000000) pt132.2 hd6.1 (by norm_num)) (imul_px (-2815091/250000000) (2815091/250000000) pt132.1 hd6.2 (by norm_num)) (by norm_num))
  have hc6 : (4727501849/5000000000) ≤ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((6:ℕ)):ℝ)) ≤ (4765127231/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc6r; exact hc6r
  have hs6 : (-3256431477/10000000000) ≤ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((6:ℕ)):ℝ)) ≤ (-189437689/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs6r; exact hs6r
  have hr6 : (3451051643/10000000000) ≤ rr 6 σ t ∧ rr 6 σ t ≤ (3527555807/10000000000) := imul_nn (3451051643/10000000000) (3527555807/10000000000) hp6 hc6 (by norm_num)
  have hi6 : (-301336229/2500000000) ≤ ii 6 σ t ∧ ii 6 σ t ≤ (-1106308183/10000000000) := imul_px (-301336229/2500000000) (-1106308183/10000000000) hp6 hs6 (by norm_num)
  have hS6 : (460215549/2000000000) ≤ SR 6 σ t ∧ SR 6 σ t ≤ (531077943/2000000000) := SR_step 5 hS5 hr6 (by norm_num)
  have hI6 : (193603/5000000) ≤ SI 6 σ t ∧ SI 6 σ t ≤ (845166677/10000000000) := SI_step 5 hI5 hi6 (by norm_num)
  have hL7 := logb7
  have hp7 : (2807515/8388608) ≤ (((7:ℕ)):ℝ)^(-σ) ∧ (((7:ℕ)):ℝ)^(-σ) ≤ (5701049/16777216) := rpow_mid 7 (by norm_num) rp301 rp302 h1 h2
  have hx7r : (13790665226348383973/512000000000000000) ≤ t * Real.log (((7:ℕ)):ℝ) ∧ t * Real.log (((7:ℕ)):ℝ) ≤ (110430400958939577/4096000000000000) := imul_nn (13790665226348383973/512000000000000000) (110430400958939577/4096000000000000) hT hL7 (by norm_num)
  have hx7 := ared 4 (1889609/1048576) (1916599/1048576) hx7r (by norm_num)
  have hd7 := dtrig _ (3717/2048) (13495/1048576) (by norm_num) hx7
  have hc7r : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1146093277/5000000000) := cos_encl2 _ (3717/2048) (isub (-101686007/400000000) (-1146093277/5000000000) (imul_py (-120863423/500000000) (-2417068269/10000000000) pt135.1 hd7.1 (by norm_num)) (imul_px (-24976343/2000000000) (24976343/2000000000) pt135.2 hd7.2 (by norm_num)) (by norm_num))
  have hs7r : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1946910643/2000000000) := sin_encl2 _ (3717/2048) (iadd (4835764959/5000000000) (1946910643/2000000000) (imul_nn (2425659941/2500000000) (9703443369/10000000000) pt135.2 hd7.1 (by norm_num)) (imul_nx (-15554923/5000000000) (15554923/5000000000) pt135.1 hd7.2 (by norm_num)) (by norm_num))
  have hc7 : (-101686007/400000000) ≤ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((7:ℕ)):ℝ)) ≤ (-1146093277/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc7r; exact hc7r
  have hs7 : (4835764959/5000000000) ≤ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((7:ℕ)):ℝ)) ≤ (1946910643/2000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs7r; exact hs7r
  have hr7 : (-863845511/10000000000) ≤ rr 7 σ t ∧ rr 7 σ t ≤ (-383576639/5000000000) := imul_px (-863845511/10000000000) (-383576639/5000000000) hp7 hc7 (by norm_num)
  have hi7 : (404610713/1250000000) ≤ ii 7 σ t ∧ ii 7 σ t ≤ (3307888799/10000000000) := imul_nn (404610713/1250000000) (3307888799/10000000000) hp7 hs7 (by norm_num)
  have hS7 : (718616117/5000000000) ≤ SR 7 σ t ∧ SR 7 σ t ≤ (1888236437/10000000000) := SR_step 6 hS6 hr7 (by norm_num)
  have hI7 : (453011463/1250000000) ≤ SI 7 σ t ∧ SI 7 σ t ≤ (1038263869/2500000000) := SI_step 6 hI6 hi7 (by norm_num)
  have hL8 := logb8
  have hp8 : (5208727/16777216) ≤ (((8:ℕ)):ℝ)^(-σ) ∧ (((8:ℕ)):ℝ)^(-σ) ≤ (2647021/8388608) := rpow_mid 8 (by norm_num) rp303 rp304 h1 h2
  have hx8r : (14737002205878371387/512000000000000000) ≤ t * Real.log (((8:ℕ)):ℝ) ∧ t * Real.log (((8:ℕ)):ℝ) ≤ (472033229961525029/16384000000000000) := imul_nn (14737002205878371387/512000000000000000) (472033229961525029/16384000000000000) hT hL8 (by norm_num)
  have hx8 := ared 4 (3827553/1048576) (3856543/1048576) hx8r (by norm_num)
  have hd8 := dtrig _ (469/128) (14495/1048576) (by norm_num) hx8
  have hc8r : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8596082829/10000000000) := cos_encl2 _ (469/128) (isub (-8734875517/10000000000) (-8596082829/10000000000) (imul_py (-2166473291/2500000000) (-4332532591/5000000000) pt138.1 hd8.1 (by norm_num)) (imul_nx (-68982353/10000000000) (68982353/10000000000) pt138.2 hd8.2 (by norm_num)) (by norm_num))
  have hs8r : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-4869950157/10000000000) := sin_encl2 _ (469/128) (iadd (-2555006529/5000000000) (-4869950157/10000000000) (imul_py (-4990220003/10000000000) (-1247435803/2500000000) pt138.2 hd8.1 (by norm_num)) (imul_nx (-23958611/2000000000) (23958611/2000000000) pt138.1 hd8.2 (by norm_num)) (by norm_num))
  have hc8 : (-8734875517/10000000000) ≤ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((8:ℕ)):ℝ)) ≤ (-8596082829/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc8r; exact hc8r
  have hs8 : (-2555006529/5000000000) ≤ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((8:ℕ)):ℝ)) ≤ (-4869950157/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs8r; exact hs8r
  have hr8 : (-137814277/500000000) ≤ rr 8 σ t ∧ rr 8 σ t ≤ (-333597129/1250000000) := imul_px (-137814277/500000000) (-333597129/1250000000) hp8 hc8 (by norm_num)
  have hi8 : (-1612462029/10000000000) ≤ ii 8 σ t ∧ ii 8 σ t ≤ (-94496611/625000000) := imul_px (-1612462029/10000000000) (-94496611/625000000) hp8 hs8 (by norm_num)
  have hS8 : (-659526653/5000000000) ≤ SR 8 σ t ∧ SR 8 σ t ≤ (-156108119/2000000000) := SR_step 7 hS7 hr8 (by norm_num)
  have hI8 : (80465187/400000000) ≤ SI 8 σ t ∧ SI 8 σ t ≤ (26411097/100000000) := SI_step 7 hI7 hi8 (by norm_num)
  have hL9 := logb9
  have hp9 : (76169/262144) ≤ (((9:ℕ)):ℝ)^(-σ) ∧ (((9:ℕ)):ℝ)^(-σ) ≤ (619903/2097152) := rpow_mid 9 (by norm_num) rp305 rp306 h1 h2
  have hx9r : (3892932644893789427/128000000000000000) ≤ t * Real.log (((9:ℕ)):ℝ) ∧ t * Real.log (((9:ℕ)):ℝ) ≤ (498769979055524197/16384000000000000) := imul_nn (3892932644893789427/128000000000000000) (498769979055524197/16384000000000000) hT hL9 (by norm_num)
  have hx9 := ared 4 (173041/32768) (173999/32768) hx9r (by norm_num)
  have hd9 := dtrig _ (10845/2048) (479/32768) (by norm_num) hx9
  have hc9r : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (1125503237/2000000000) := cos_encl2 _ (10845/2048) (isub (1345716563/2500000000) (1125503237/2000000000) (imul_nn (550489711/1000000000) (5505485327/10000000000) pt141.1 hd9.1 (by norm_num)) (imul_nx (-61015429/5000000000) (61015429/5000000000) pt141.2 hd9.2 (by norm_num)) (by norm_num))
  have hs9r : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ) - ((4:ℕ):ℝ) * (2 * Real.pi)) ≤ (-206666523/250000000) := sin_encl2 _ (10845/2048) (iadd (-1053563791/1250000000) (-206666523/250000000) (imul_py (-260875987/312500000) (-521696229/625000000) pt141.2 hd9.1 (by norm_num)) (imul_px (-10059843/1250000000) (10059843/1250000000) pt141.1 hd9.2 (by norm_num)) (by norm_num))
  have hc9 : (1345716563/2500000000) ≤ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((9:ℕ)):ℝ)) ≤ (1125503237/2000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc9r; exact hc9r
  have hs9 : (-1053563791/1250000000) ≤ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((9:ℕ)):ℝ)) ≤ (-206666523/250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs9r; exact hs9r
  have hr9 : (19550683/125000000) ≤ rr 9 σ t ∧ rr 9 σ t ≤ (831726591/5000000000) := imul_nn (19550683/125000000) (831726591/5000000000) hp9 hc9 (by norm_num)
  have hi9 : (-2491406841/10000000000) ≤ ii 9 σ t ∧ ii 9 σ t ≤ (-600493713/2500000000) := imul_px (-2491406841/10000000000) (-600493713/2500000000) hp9 hs9 (by norm_num)
  have hS9 : (122500667/5000000000) ≤ SR 9 σ t ∧ SR 9 σ t ≤ (882912587/10000000000) := SR_step 8 hS8 hr9 (by norm_num)
  have hI9 : (-239888583/5000000000) ≤ SI 9 σ t ∧ SI 9 σ t ≤ (1868241/78125000) := SI_step 8 hI8 hi9 (by norm_num)
  have hL10 := logb10
  have hp10 : (4594303/16777216) ≤ (((10:ℕ)):ℝ)^(-σ) ∧ (((10:ℕ)):ℝ)^(-σ) ≤ (4677703/16777216) := rpow_mid 10 (by norm_num) rp307 rp308 h1 h2
  have hx10r : (1631842055404217057/51200000000000000) ≤ t * Real.log (((10:ℕ)):ℝ) ∧ t * Real.log (((10:ℕ)):ℝ) ≤ (261343408054925463/8192000000000000) := imul_nn (1631842055404217057/51200000000000000) (261343408054925463/8192000000000000) hT hL10 (by norm_num)
  have hx10 := ared 5 (478135/1048576) (510025/1048576) hx10r (by norm_num)
  have hd10 := dtrig _ (965/2048) (15945/1048576) (by norm_num) hx10
  have hc10r : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2244827433/2500000000) := cos_encl2 _ (965/2048) (isub (4420110887/5000000000) (2244827433/2500000000) (imul_nn (1781850133/2000000000) (8910280841/10000000000) pt144.1 hd10.1 (by norm_num)) (imul_px (-69028891/10000000000) (69028891/10000000000) pt144.2 hd10.2 (by norm_num)) (by norm_num))
  have hs10r : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (1168743643/2500000000) := sin_encl2 _ (965/2048) (iadd (550433033/1250000000) (1168743643/2500000000) (imul_nn (2269478499/5000000000) (2269740919/5000000000) pt144.2 hd10.1 (by norm_num)) (imul_px (-67746367/5000000000) (67746367/5000000000) pt144.1 hd10.2 (by norm_num)) (by norm_num))
  have hc10 : (4420110887/5000000000) ≤ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((10:ℕ)):ℝ)) ≤ (2244827433/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc10r; exact hc10r
  have hs10 : (550433033/1250000000) ≤ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((10:ℕ)):ℝ)) ≤ (1168743643/2500000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs10r; exact hs10r
  have hr10 : (605205557/2500000000) ≤ rr 10 σ t ∧ rr 10 σ t ≤ (15647167/62500000) := imul_nn (605205557/2500000000) (15647167/62500000) hp10 hc10 (by norm_num)
  have hi10 : (301463143/2500000000) ≤ ii 10 σ t ∧ ii 10 σ t ≤ (1303442871/10000000000) := imul_nn (301463143/2500000000) (1303442871/10000000000) hp10 hs10 (by norm_num)
  have hS10 : (1332911781/5000000000) ≤ SR 10 σ t ∧ SR 10 σ t ≤ (3386459307/10000000000) := SR_step 9 hS9 hr10 (by norm_num)
  have hI10 : (363037703/5000000000) ≤ SI 10 σ t ∧ SI 10 σ t ≤ (1542577719/10000000000) := SI_step 9 hI9 hi10 (by norm_num)
  have hL11 := logb11
  have hp11 : (272155/1048576) ≤ (((11:ℕ)):ℝ)^(-σ) ∧ (((11:ℕ)):ℝ)^(-σ) ≤ (1109207/4194304) := rpow_mid 11 (by norm_num) rp309 rp310 h1 h2
  have hx11r : (8496941899157707379/256000000000000000) ≤ t * Real.log (((11:ℕ)):ℝ) ∧ t * Real.log (((11:ℕ)):ℝ) ≤ (544322226925432701/16384000000000000) := imul_nn (8496941899157707379/256000000000000000) (544322226925432701/16384000000000000) hT hL11 (by norm_num)
  have hx11 := ared 5 (1861389/1048576) (1894643/1048576) hx11r (by norm_num)
  have hd11 := dtrig _ (917/512) (16627/1048576) (by norm_num) hx11
  have hc11r : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-1014711861/5000000000) := cos_encl2 _ (917/512) (isub (-2339174261/10000000000) (-1014711861/5000000000) (imul_py (-136527269/625000000) (-2184161679/10000000000) pt147.1 hd11.1 (by norm_num)) (imul_px (-154737957/10000000000) (154737957/10000000000) pt147.2 hd11.2 (by norm_num)) (by norm_num))
  have hs11r : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (9793133731/10000000000) := sin_encl2 _ (917/512) (iadd (486131541/500000000) (9793133731/10000000000) (imul_nn (1951453773/2000000000) (4879247843/5000000000) pt147.2 hd11.1 (by norm_num)) (imul_nx (-6927609/2000000000) (6927609/2000000000) pt147.1 hd11.2 (by norm_num)) (by norm_num))
  have hc11 : (-2339174261/10000000000) ≤ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((11:ℕ)):ℝ)) ≤ (-1014711861/5000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc11r; exact hc11r
  have hs11 : (486131541/500000000) ≤ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((11:ℕ)):ℝ)) ≤ (9793133731/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs11r; exact hs11r
  have hr11 : (-38662977/625000000) ≤ rr 11 σ t ∧ rr 11 σ t ≤ (-32920707/625000000) := imul_px (-38662977/625000000) (-32920707/625000000) hp11 hc11 (by norm_num)
  have hi11 : (630870483/2500000000) ≤ ii 11 σ t ∧ ii 11 σ t ≤ (517969727/2000000000) := imul_nn (630870483/2500000000) (517969727/2000000000) hp11 hs11 (by norm_num)
  have hS11 : (204721593/1000000000) ≤ SR 11 σ t ∧ SR 11 σ t ≤ (571945599/2000000000) := SR_step 10 hS10 hr11 (by norm_num)
  have hI11 : (1624778669/5000000000) ≤ SI 11 σ t ∧ SI 11 σ t ≤ (2066213177/5000000000) := SI_step 10 hI10 hi11 (by norm_num)
  have hL12 := logb12
  have hp12 : (2073243/8388608) ≤ (((12:ℕ)):ℝ)^(-σ) ∧ (((12:ℕ)):ℝ)^(-σ) ≤ (2113887/8388608) := rpow_mid 12 (by norm_num) rp311 rp312 h1 h2
  have hx12r : (17610533427040915481/512000000000000000) ≤ t * Real.log (((12:ℕ)):ℝ) ∧ t * Real.log (((12:ℕ)):ℝ) ≤ (564073809502078711/16384000000000000) := imul_nn (17610533427040915481/512000000000000000) (564073809502078711/16384000000000000) hT hL12 (by norm_num)
  have hx12 := ared 5 (1562191/524288) (1579441/524288) hx12r (by norm_num)
  have hd12 := dtrig _ (767/256) (8625/524288) (by norm_num) hx12
  have hc12r : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-49345733/50000000) := cos_encl2 _ (767/256) (isub (-9918188439/10000000000) (-49345733/50000000) (imul_py (-197886739/200000000) (-9892998089/10000000000) pt150.1 hd12.1 (by norm_num)) (imul_px (-23851489/10000000000) (23851489/10000000000) pt150.2 hd12.2 (by norm_num)) (by norm_num))
  have hs12r : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (201578921/1250000000) := sin_encl2 _ (767/256) (iadd (1286894037/10000000000) (201578921/1250000000) (imul_nn (1449664607/10000000000) (724930399/5000000000) pt150.2 hd12.1 (by norm_num)) (imul_nx (-16277057/1000000000) (16277057/1000000000) pt150.1 hd12.2 (by norm_num)) (by norm_num))
  have hc12 : (-9918188439/10000000000) ≤ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((12:ℕ)):ℝ)) ≤ (-49345733/50000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc12r; exact hc12r
  have hs12 : (1286894037/10000000000) ≤ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((12:ℕ)):ℝ)) ≤ (201578921/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs12r; exact hs12r
  have hr12 : (-2499333573/10000000000) ≤ rr 12 σ t ∧ rr 12 σ t ≤ (-76223683/312500000) := imul_px (-2499333573/10000000000) (-76223683/312500000) hp12 hc12 (by norm_num)
  have hi12 : (79513909/2500000000) ≤ ii 12 σ t ∧ ii 12 σ t ≤ (40637499/1000000000) := imul_nn (79513909/2500000000) (40637499/1000000000) hp12 hs12 (by norm_num)
  have hS12 : (-452117643/10000000000) ≤ SR 12 σ t ∧ SR 12 σ t ≤ (420570139/10000000000) := SR_step 11 hS11 hr12 (by norm_num)
  have hI12 : (1783806487/5000000000) ≤ SI 12 σ t ∧ SI 12 σ t ≤ (70918771/156250000) := SI_step 11 hI11 hi12 (by norm_num)
  have hL13 := logb13
  have hp13 : (3963935/16777216) ≤ (((13:ℕ)):ℝ)^(-σ) ∧ (((13:ℕ)):ℝ)^(-σ) ≤ (4044173/16777216) := rpow_mid 13 (by norm_num) rp313 rp314 h1 h2
  have hx13r : (18177796096323265113/512000000000000000) ≤ t * Real.log (((13:ℕ)):ℝ) ∧ t * Real.log (((13:ℕ)):ℝ) ≤ (58224350414397161/1638400000000000) := imul_nn (18177796096323265113/512000000000000000) (58224350414397161/1638400000000000) hT hL13 (by norm_num)
  have hx13 := ared 5 (535767/131072) (540201/131072) hx13r (by norm_num)
  have hd13 := dtrig _ (4203/1024) (2217/131072) (by norm_num) hx13
  have hc13r : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-348235267/625000000) := cos_encl2 _ (4203/1024) (isub (-1170052963/2000000000) (-348235267/625000000) (imul_py (-713927881/1250000000) (-5710606039/10000000000) pt153.1 hd13.1 (by norm_num)) (imul_nx (-138841767/10000000000) (138841767/10000000000) pt153.2 hd13.2 (by norm_num)) (by norm_num))
  have hs13r : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-8110731309/10000000000) := sin_encl2 _ (4203/1024) (iadd (-8305115741/10000000000) (-8110731309/10000000000) (imul_py (-8208510631/10000000000) (-8207336419/10000000000) pt153.2 hd13.1 (by norm_num)) (imul_nx (-9660511/1000000000) (9660511/1000000000) pt153.1 hd13.2 (by norm_num)) (by norm_num))
  have hc13 : (-1170052963/2000000000) ≤ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((13:ℕ)):ℝ)) ≤ (-348235267/625000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc13r; exact hc13r
  have hs13 : (-8305115741/10000000000) ≤ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((13:ℕ)):ℝ)) ≤ (-8110731309/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs13r; exact hs13r
  have hr13 : (-1410215081/10000000000) ≤ rr 13 σ t ∧ rr 13 σ t ≤ (-52657393/400000000) := imul_px (-1410215081/10000000000) (-52657393/400000000) hp13 hc13 (by norm_num)
  have hi13 : (-2001960567/10000000000) ≤ ii 13 σ t ∧ ii 13 σ t ≤ (-1916313869/10000000000) := imul_px (-2001960567/10000000000) (-1916313869/10000000000) hp13 hs13 (by norm_num)
  have hS13 : (-465583181/2500000000) ≤ SR 13 σ t ∧ SR 13 σ t ≤ (-447932343/5000000000) := SR_step 12 hS12 hr13 (by norm_num)
  have hI13 : (1565652407/10000000000) ≤ SI 13 σ t ∧ SI 13 σ t ≤ (104899499/400000000) := SI_step 12 hI12 hi13 (by norm_num)
  have hL14 := logb14
  have hp14 : (950523/4194304) ≤ (((14:ℕ)):ℝ)^(-σ) ∧ (((14:ℕ)):ℝ)^(-σ) ≤ (3881301/16777216) := rpow_mid 14 (by norm_num) rp315 rp316 h1 h2
  have hx14r : (233787491187208573/6400000000000000) ≤ t * Real.log (((14:ℕ)):ℝ) ∧ t * Real.log (((14:ℕ)):ℝ) ≤ (74883251727858313/2048000000000000) := imul_nn (233787491187208573/6400000000000000) (74883251727858313/2048000000000000) hT hL14 (by norm_num)
  have hx14 := ared 5 (670219/131072) (674805/131072) hx14r (by norm_num)
  have hd14 := dtrig _ (2627/512) (2293/131072) (by norm_num) hx14
  have hc14r : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (4223479657/10000000000) := cos_encl2 _ (2627/512) (isub (487895591/1250000000) (4223479657/10000000000) (imul_nn (1015752819/2500000000) (4063633109/10000000000) pt156.1 hd14.1 (by norm_num)) (imul_nx (-39961637/2500000000) (39961637/2500000000) pt156.2 hd14.2 (by norm_num)) (by norm_num))
  have hs14r : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-566539227/625000000) := sin_encl2 _ (2627/512) (iadd (-9208205863/10000000000) (-566539227/625000000) (imul_py (-1827423169/2000000000) (-182714353/200000000) pt156.2 hd14.1 (by norm_num)) (imul_px (-35545009/5000000000) (35545009/5000000000) pt156.1 hd14.2 (by norm_num)) (by norm_num))
  have hc14 : (487895591/1250000000) ≤ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((14:ℕ)):ℝ)) ≤ (4223479657/10000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc14r; exact hc14r
  have hs14 : (-9208205863/10000000000) ≤ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((14:ℕ)):ℝ)) ≤ (-566539227/625000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs14r; exact hs14r
  have hr14 : (55284021/625000000) ≤ rr 14 σ t ∧ rr 14 σ t ≤ (977074851/10000000000) := imul_nn (55284021/625000000) (977074851/10000000000) hp14 hc14 (by norm_num)
  have hi14 : (-1065129597/5000000000) ≤ ii 14 σ t ∧ ii 14 σ t ≤ (-128390447/625000000) := imul_px (-1065129597/5000000000) (-128390447/625000000) hp14 hs14 (by norm_num)
  have hS14 : (-244447097/2500000000) ≤ SR 14 σ t ∧ SR 14 σ t ≤ (16242033/2000000000) := SR_step 13 hS13 hr14 (by norm_num)
  have hI14 : (-564606787/10000000000) ≤ SI 14 σ t ∧ SI 14 σ t ≤ (568240323/10000000000) := SI_step 13 hI13 hi14 (by norm_num)
  have hL15 := logb15
  have hp15 : (3657365/16777216) ≤ (((15:ℕ)):ℝ)^(-σ) ∧ (((15:ℕ)):ℝ)^(-σ) ≤ (933893/4194304) := rpow_mid 15 (by norm_num) rp317 rp318 h1 h2
  have hx15r : (19191951775204707577/512000000000000000) ≤ t * Real.log (((15:ℕ)):ℝ) ∧ t * Real.log (((15:ℕ)):ℝ) ≤ (2401278889259393/64000000000000) := imul_nn (19191951775204707577/512000000000000000) (2401278889259393/64000000000000) hT hL15 (by norm_num)
  have hx15 := ared 5 (6363127/1048576) (6401033/1048576) hx15r (by norm_num)
  have hd15 := dtrig _ (12465/2048) (18953/1048576) (by norm_num) hx15
  have hc15r : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (2460596843/2500000000) := cos_encl2 _ (12465/2048) (isub (9770114897/10000000000) (2460596843/2500000000) (imul_nn (980545013/1000000000) (9807052139/10000000000) pt159.1 hd15.1 (by norm_num)) (imul_nx (-35335233/10000000000) (35335233/10000000000) pt159.2 hd15.2 (by norm_num)) (by norm_num))
  have hs15r : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ) - ((5:ℕ):ℝ) * (2 * Real.pi)) ≤ (-222167803/1250000000) := sin_encl2 _ (12465/2048) (iadd (-2132186493/10000000000) (-222167803/1250000000) (imul_py (-195492413/1000000000) (-1954604787/10000000000) pt159.2 hd15.1 (by norm_num)) (imul_px (-177262363/10000000000) (177262363/10000000000) pt159.1 hd15.2 (by norm_num)) (by norm_num))
  have hc15 : (9770114897/10000000000) ≤ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((15:ℕ)):ℝ)) ≤ (2460596843/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc15r; exact hc15r
  have hs15 : (-2132186493/10000000000) ≤ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((15:ℕ)):ℝ)) ≤ (-222167803/1250000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs15r; exact hs15r
  have hr15 : (532461349/2500000000) ≤ rr 15 σ t ∧ rr 15 σ t ≤ (2191480797/10000000000) := imul_nn (532461349/2500000000) (2191480797/10000000000) hp15 hc15 (by norm_num)
  have hi15 : (-474747191/10000000000) ≤ ii 15 σ t ∧ ii 15 σ t ≤ (-77490687/2000000000) := imul_px (-474747191/10000000000) (-77490687/2000000000) hp15 hs15 (by norm_num)
  have hS15 : (72003563/625000000) ≤ SR 15 σ t ∧ SR 15 σ t ≤ (1136345481/5000000000) := SR_step 14 hS14 hr15 (by norm_num)
  have hI15 : (-519676989/5000000000) ≤ SI 15 σ t ∧ SI 15 σ t ≤ (22598361/1250000000) := SI_step 14 hI14 hi15 (by norm_num)
  have hL16 := logb16
  have hp16 : (3526973/16777216) ≤ (((16:ℕ)):ℝ)^(-σ) ∧ (((16:ℕ)):ℝ)^(-σ) ≤ (225263/1048576) := rpow_mid 16 (by norm_num) rp319 rp320 h1 h2
  have hx16r : (9824668137253336627/256000000000000000) ≤ t * Real.log (((16:ℕ)):ℝ) ∧ t * Real.log (((16:ℕ)):ℝ) ≤ (157344409987158363/4096000000000000) := imul_nn (9824668137253336627/256000000000000000) (157344409987158363/4096000000000000) hT hL16 (by norm_num)
  have hx16 := ared 6 (177863/262144) (187449/262144) hx16r (by norm_num)
  have hd16 := dtrig _ (1427/2048) (4793/262144) (by norm_num) hx16
  have hc16r : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (311459181/400000000) := cos_encl2 _ (1427/2048) (isub (3775262333/5000000000) (311459181/400000000) (imul_nn (1916965287/2500000000) (7669143043/10000000000) pt162.1 hd16.1 (by norm_num)) (imul_px (-58668241/5000000000) (58668241/5000000000) pt162.2 hd16.2 (by norm_num)) (by norm_num))
  have hs16r : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (6557716643/10000000000) := sin_encl2 _ (1427/2048) (iadd (6276201131/10000000000) (6557716643/10000000000) (imul_nn (3208211273/5000000000) (1604373807/2500000000) pt162.2 hd16.1 (by norm_num)) (imul_px (-28044283/2000000000) (28044283/2000000000) pt162.1 hd16.2 (by norm_num)) (by norm_num))
  have hc16 : (3775262333/5000000000) ≤ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((16:ℕ)):ℝ)) ≤ (311459181/400000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc16r; exact hc16r
  have hs16 : (6276201131/10000000000) ≤ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((16:ℕ)):ℝ)) ≤ (6557716643/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs16r; exact hs16r
  have hr16 : (1587301291/10000000000) ≤ rr 16 σ t ∧ rr 16 σ t ≤ (1672750223/10000000000) := imul_nn (1587301291/10000000000) (1672750223/10000000000) hp16 hc16 (by norm_num)
  have hi16 : (263881587/2000000000) ≤ ii 16 σ t ∧ ii 16 σ t ≤ (1408778119/10000000000) := imul_nn (263881587/2000000000) (1408778119/10000000000) hp16 hs16 (by norm_num)
  have hS16 : (2739358299/10000000000) ≤ SR 16 σ t ∧ SR 16 σ t ≤ (789088237/2000000000) := SR_step 15 hS15 hr16 (by norm_num)
  have hI16 : (280053957/10000000000) ≤ SI 16 σ t ∧ SI 16 σ t ≤ (1589565007/10000000000) := SI_step 15 hI15 hi16 (by norm_num)
  have hL17 := logb17
  have hp17 : (1704363/8388608) ≤ (((17:ℕ)):ℝ)^(-σ) ∧ (((17:ℕ)):ℝ)^(-σ) ≤ (1742511/8388608) := rpow_mid 17 (by norm_num) rp321 rp322 h1 h2
  have hx17r : (5019745742329935253/128000000000000000) ≤ t * Real.log (((17:ℕ)):ℝ) ∧ t * Real.log (((17:ℕ)):ℝ) ≤ (643139429100964197/16384000000000000) := imul_nn (5019745742329935253/128000000000000000) (643139429100964197/16384000000000000) hT hL17 (by norm_num)
  have hx17 := ared 6 (397739/262144) (407637/262144) hx17r (by norm_num)
  have hd17 := dtrig _ (1573/1024) (4949/262144) (by norm_num) hx17
  have hc17r : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (53524169/1000000000) := cos_encl2 _ (1573/1024) (isub (15782801/1000000000) (53524169/1000000000) (imul_nn (346503969/10000000000) (346565731/10000000000) pt165.1 hd17.1 (by norm_num)) (imul_px (-188675959/10000000000) (188675959/10000000000) pt165.2 hd17.2 (by norm_num)) (by norm_num))
  have hs17r : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (10000535599/10000000000) := sin_encl2 _ (1573/1024) (iadd (9985669011/10000000000) (10000535599/10000000000) (imul_nn (2498052951/2500000000) (4996996403/5000000000) pt165.2 hd17.1 (by norm_num)) (imul_px (-6542793/10000000000) (6542793/10000000000) pt165.1 hd17.2 (by norm_num)) (by norm_num))
  have hc17 : (15782801/1000000000) ≤ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((17:ℕ)):ℝ)) ≤ (53524169/1000000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc17r; exact hc17r
  have hs17 : (9985669011/10000000000) ≤ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((17:ℕ)):ℝ)) ≤ (10000535599/10000000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs17r; exact hs17r
  have hr17 : (1002089/312500000) ≤ rr 17 σ t ∧ rr 17 σ t ≤ (111182277/10000000000) := imul_nn (1002089/312500000) (111182277/10000000000) hp17 hc17 (by norm_num)
  have hi17 : (126802957/625000000) ≤ ii 17 σ t ∧ ii 17 σ t ≤ (6491707/31250000) := imul_nn (126802957/625000000) (6491707/31250000) hp17 hs17 (by norm_num)
  have hS17 : (2771425147/10000000000) ≤ SR 17 σ t ∧ SR 17 σ t ≤ (2028311731/5000000000) := SR_step 16 hS16 hr17 (by norm_num)
  have hI17 : (2308901269/10000000000) ≤ SI 17 σ t ∧ SI 17 σ t ≤ (3666911247/10000000000) := SI_step 16 hI16 hi17 (by norm_num)
  have hL18 := logb18
  have hp18 : (3300873/16777216) ≤ (((18:ℕ)):ℝ)^(-σ) ∧ (((18:ℕ)):ℝ)^(-σ) ≤ (3376263/16777216) := rpow_mid 18 (by norm_num) rp323 rp324 h1 h2
  have hx18r : (2560508081025431561/64000000000000000) ≤ t * Real.log (((18:ℕ)):ℝ) ∧ t * Real.log (((18:ℕ)):ℝ) ≤ (32805719452131631/819200000000000) := imul_nn (2560508081025431561/64000000000000000) (32805719452131631/819200000000000) hT hL18 (by norm_num)
  have hx18 := ared 6 (151311/65536) (153841/65536) hx18r (by norm_num)
  have hd18 := dtrig _ (149/64) (1265/65536) (by norm_num) hx18
  have hc18r : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-53826257/80000000) := cos_encl2 _ (149/64) (isub (-7010092399/10000000000) (-53826257/80000000) (imul_py (-1373965431/2000000000) (-6868547369/10000000000) pt168.1 hd18.1 (by norm_num)) (imul_px (-35066311/2500000000) (35066311/2500000000) pt168.2 hd18.2 (by norm_num)) (by norm_num))
  have hs18r : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (14798683/20000000) := sin_encl2 _ (149/64) (iadd (7132779907/10000000000) (14798683/20000000) (imul_nn (45408649/62500000) (7266737567/10000000000) pt168.2 hd18.1 (by norm_num)) (imul_nx (-132603933/10000000000) (132603933/10000000000) pt168.1 hd18.2 (by norm_num)) (by norm_num))
  have hc18 : (-7010092399/10000000000) ≤ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((18:ℕ)):ℝ)) ≤ (-53826257/80000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc18r; exact hc18r
  have hs18 : (7132779907/10000000000) ≤ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((18:ℕ)):ℝ)) ≤ (14798683/20000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs18r; exact hs18r
  have hr18 : (-705358851/5000000000) ≤ rr 18 σ t ∧ rr 18 σ t ≤ (-1323771763/10000000000) := imul_px (-705358851/5000000000) (-1323771763/10000000000) hp18 hc18 (by norm_num)
  have hi18 : (701677817/5000000000) ≤ ii 18 σ t ∧ ii 18 σ t ≤ (372262641/2500000000) := imul_nn (701677817/5000000000) (372262641/2500000000) hp18 hs18 (by norm_num)
  have hS18 : (272141489/2000000000) ≤ SR 18 σ t ∧ SR 18 σ t ≤ (2732851699/10000000000) := SR_step 17 hS17 hr18 (by norm_num)
  have hI18 : (3712256903/10000000000) ≤ SI 18 σ t ∧ SI 18 σ t ≤ (5155961811/10000000000) := SI_step 17 hI17 hi18 (by norm_num)
  have hL19 := logb19
  have hp19 : (3201995/16777216) ≤ (((19:ℕ)):ℝ)^(-σ) ∧ (((19:ℕ)):ℝ)^(-σ) ≤ (3276511/16777216) := rpow_mid 19 (by norm_num) rp325 rp326 h1 h2
  have hx19r : (20867239045345891413/512000000000000000) ≤ t * Real.log (((19:ℕ)):ℝ) ∧ t * Real.log (((19:ℕ)):ℝ) ≤ (83548456033873159/2048000000000000) := imul_nn (20867239045345891413/512000000000000000) (83548456033873159/2048000000000000) hT hL19 (by norm_num)
  have hx19 := ared 6 (3205717/1048576) (3246507/1048576) hx19r (by norm_num)
  have hd19 := dtrig _ (6301/2048) (20395/1048576) (by norm_num) hx19
  have hc19r : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (-2491104519/2500000000) := cos_encl2 _ (6301/2048) (isub (-1951474/1953125) (-2491104519/2500000000) (imul_py (-498946313/500000000) (-1247129837/1250000000) pt171.1 hd19.1 (by norm_num)) (imul_px (-631031/500000000) (631031/500000000) pt171.2 hd19.2 (by norm_num)) (by norm_num))
  have hs19r : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ) - ((6:ℕ):ℝ) * (2 * Real.pi)) ≤ (33718431/400000000) := sin_encl2 _ (6301/2048) (iadd (454654059/10000000000) (33718431/400000000) (imul_nn (10136657/156250000) (324434393/5000000000) pt171.2 hd19.1 (by norm_num)) (imul_nx (-194091989/10000000000) (194091989/10000000000) pt171.1 hd19.2 (by norm_num)) (by norm_num))
  have hc19 : (-1951474/1953125) ≤ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((19:ℕ)):ℝ)) ≤ (-2491104519/2500000000) := by
    rw [Real.cos_periodic.sub_nat_mul_eq] at hc19r; exact hc19r
  have hs19 : (454654059/10000000000) ≤ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((19:ℕ)):ℝ)) ≤ (33718431/400000000) := by
    rw [Real.sin_periodic.sub_nat_mul_eq] at hs19r; exact hs19r
  have hr19 : (-1951301889/10000000000) ≤ rr 19 σ t ∧ rr 19 σ t ≤ (-4754367/25000000) := imul_px (-1951301889/10000000000) (-4754367/25000000) hp19 hc19 (by norm_num)
  have hi19 : (86772443/10000000000) ≤ ii 19 σ t ∧ ii 19 σ t ≤ (10289141/625000000) := imul_nn (86772443/10000000000) (10289141/625000000) hp19 hs19 (by norm_num)
  have hS19 : (-147648611/2500000000) ≤ SR 19 σ t ∧ SR 19 σ t ≤ (831104899/10000000000) := SR_step 18 hS18 hr19 (by norm_num)
  have hI19 : (1899514673/5000000000) ≤ SI 19 σ t ∧ SI 19 σ t ≤ (5320588067/10000000000) := SI_step 18 hI18 hi19 (by norm_num)
  have e1 := imul_nx (-370101401/10000000000) (262999089/10000000000) hM hS19 (by norm_num)
  have e2 := imul_nn (52585392529/10000000000) (73716643751/10000000000) hT hI19 (by norm_num)
  have e3 := icmul (-37074735891/10000000000) (-90332973/25000000) (((19:ℕ)):ℝ) (by positivity) hr19 (by norm_num)
  have hPR : (15140555237/10000000000) ≤ PRe 19 σ t ∧ PRe 19 σ t ≤ (946161341/250000000) := iadd (15140555237/10000000000) (946161341/250000000) (iadd (6526911391/1250000000) (1849491071/250000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul_px (-8182674487/10000000000) (179920971/156250000) hT hS19 (by norm_num)
  have f2 := imul_py (-1184662187/5000000000) (-831037669/5000000000) hM hI19 (by norm_num)
  have f3 := icmul (1648676417/10000000000) (195493679/625000000) (((19:ℕ)):ℝ) (by positivity) hi19 (by norm_num)
  have hPI : (-9648498013/10000000000) ≤ PIm 19 σ t ∧ PIm 19 σ t ≤ (12235590101/10000000000) := isub (-9648498013/10000000000) (12235590101/10000000000) (isub (-6520599149/10000000000) (6942133259/5000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hsg : (71/128) ≤ σ ∧ σ ≤ (9/16) := ⟨h1, h2⟩
  have h2s : (7/64) ≤ 2*σ-1 ∧ 2*σ-1 ≤ (1/8) := ⟨by linarith, by linarith⟩
  have u1 := imul_nx (33280569/400000000) (868939123/10000000000) hM hr19 (by norm_num)
  have u2 := imul_nn (120108653/1000000000) (1140446781/5000000000) hT hi19 (by norm_num)
  have hY := iadd (406620151/2000000000) (629966537/2000000000) u1 u2 (by norm_num)
  have v1 := imul_px (-27035249561/10000000000) (-26323592913/10000000000) hT hr19 (by norm_num)
  have v2 := imul_py (-7331013/1000000000) (-37962943/10000000000) hM hi19 (by norm_num)
  have hYI := isub (-13498643309/5000000000) (-26250282783/10000000000) v1 v2 (by norm_num)
  have hm := imul_py (-2504882813/10000000000) (-606689453/2500000000) hM hsg (by norm_num)
  have hsq := isq (by norm_num) hT
  have hw := isub (-480527430177/2500000000) (-1918380165099/10000000000) hm hsq (by norm_num)
  have hwi := imul_nn (3784866333/2500000000) (8659362793/5000000000) hT h2s (by norm_num)
  have g1 := imul_nx (2850213547/78125000) (375061632889/10000000000) hw hr19 (by norm_num)
  have g2 := imul_nn (131368839/10000000000) (17819481/625000000) hwi hi19 (by norm_num)
  have hZ := iadd (72991740571/2000000000) (75069348917/2000000000) g1 g2 (by norm_num)
  have g3 := imul_px (-844851549/2500000000) (-1439571487/5000000000) hwi hr19 (by norm_num)
  have g4 := imul_py (-6328594539/2000000000) (-2080781669/1250000000) hw hi19 (by norm_num)
  have hZI := isub (3316711789/2500000000) (28763829721/10000000000) g3 g4 (by norm_num)
  have hPR2 : (15166334959/10000000000) ≤ PRe2 19 σ t ∧ PRe2 19 σ t ≤ (7695232183/2000000000) := PRe2_encl 19 (by norm_num) hPR hY hZ (by norm_num)
  have hPI2 : (441853913/1250000000) ≤ PIm2 19 σ t ∧ PIm2 19 σ t ≤ (12930195279/5000000000) := PIm2_encl 19 (by norm_num) hPI hYI hZI (by norm_num)
  have hdR : (15166334959/10000000000)^2 ≤ PRe2 19 σ t ^ 2 := sq_lo_pos hPR2 (by norm_num) (by norm_num)
  have hdI : (441853913/1250000000)^2 ≤ PIm2 19 σ t ^ 2 := sq_lo_pos hPI2 (by norm_num) (by norm_num)
  exact crit2_of_bounds 19 σ t (71/128) (9/16) (28375/2048) (3276511/16777216) (15166334959/10000000000) (441853913/1250000000) (by norm_num) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp19.2 hdR hdI (by norm_num)

end RB2_H_c28
end EM

#print axioms EM.RB2_H_c28.tile0
#print axioms EM.RB2_H_c28.tile1
#print axioms EM.RB2_H_c28.tile2
#print axioms EM.RB2_H_c28.tile3
#print axioms EM.RB2_H_c28.tile4
#print axioms EM.RB2_H_c28.tile5
#print axioms EM.RB2_H_c28.tile6
#print axioms EM.RB2_H_c28.tile7
#print axioms EM.RB2_H_c28.tile8
#print axioms EM.RB2_H_c28.tile9
